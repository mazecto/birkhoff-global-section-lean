#!/usr/bin/env python3
"""Turn the separate-files layout into one linked library.

    python scripts/link.py OUTDIR

For every theorem X, the stub `Theorems/Thm_X.lean` (statement with `sorry`) and the proof
`Solutions/Sol_X.lean` (`theorem solution`) become one module `OUTDIR/Theorems/Thm_X.lean`:

* the imports of both files;
* the proof file inside a `section`, with every declaration made `private`;
* the text of the stub, with `sorry` replaced by an application of `solution`.

Imports of other theorems keep their module names, so they now load real proofs. Helpers are private
because the proof files were written independently and reuse names. Files in `scripts/link_overrides/`
replace the generated module of the same name. `FIXES` qualifies names that become ambiguous.
"""
import os, re, shutil, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IMPORT = re.compile(r"^(?:public )?import (?:all )?([^\s]+)[ \t]*$", re.M)
KW = r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|alias|irreducible_def)"
MOD = r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public)\s+)*"
NOTATION = r"(?:notation3?|infixl?|infixr|prefix|postfix|macro|syntax|elab|macro_rules)"


def read(p):
    with open(p, encoding="utf8") as f:
        return f.read()


# Linking makes more definitions visible, so a short name in a proof can change its meaning. For these
# theorems, (short name, intended full name).
FIXES = {
    "BirkhoffGlobalSection_disk_and_linking_of_position_isotopy":
        [("radialNormalize", "HryniewiczCriterion.radialNormalize")],
}

# Proofs that need a higher limit than the default because linking makes more instances visible.
HEARTBEATS = {
    "FiniteEnergyPlane_exists_holoDisk_C1_close_of_linearization_onto": 1000000,
    "FiniteEnergyPlane_finiteDimensional_ker_isClosed_range_of_isCROperator_puncturedDisk": 1000000,
}

TOKEN = re.compile(r"--|/-|'\"'|\"")
NEST = re.compile(r"/-|-/")
STRING = re.compile(r'(?:[^"\\]|\\.)*', re.S)
CACHE = {}


def blank(src):
    """`src` with comments and strings replaced by spaces (same length, newlines kept)."""
    if src in CACHE:
        return CACHE[src]
    out, i = [], 0

    def wipe(a, b):
        out.append(re.sub(r"[^\n]", " ", src[a:b]))

    while True:
        m = TOKEN.search(src, i)
        if not m:
            break
        out.append(src[i:m.start()])
        t, j = m.group(0), m.end()
        if t == "--":
            j = src.find("\n", j)
            j = len(src) if j < 0 else j
            wipe(m.start(), j)
        elif t == "/-":
            depth = 1
            while depth:
                k = NEST.search(src, j)
                if not k:
                    j = len(src)
                    break
                depth, j = depth + (1 if k.group(0) == "/-" else -1), k.end()
            wipe(m.start(), j)
        elif t == '"':
            j = STRING.match(src, j).end()
            out.append('"')
            wipe(m.end(), j)
        else:
            out.append(t)
        i = j
        if t == '"' and i < len(src):
            out.append('"')
            i += 1
    out.append(src[i:])
    CACHE.clear()
    CACHE[src] = "".join(out)
    return CACHE[src]


def split_imports(src):
    """(text before the first import, imported modules, body)."""
    b = blank(src)
    ms = [m for m in IMPORT.finditer(b)]
    if not ms:
        return "", [], src
    return src[:ms[0].start()].strip(), [m.group(1) for m in ms], src[ms[-1].end():]


def attr_end(b, i):
    """Skip attribute blocks `@[...]` starting at `i`."""
    while b.startswith("@[", i):
        d, j = 0, i + 1
        while j < len(b):
            d += {"[": 1, "]": -1}.get(b[j], 0)
            j += 1
            if d == 0:
                break
        while j < len(b) and b[j].isspace():
            j += 1
        i = j
    return i


def privatize(src):
    """Make every declaration private and every notation local."""
    b, ins = blank(src), []
    for m in re.finditer(r"^[ \t]*", b, re.M):
        i = m.end()
        k = re.match(r"(?:(?:open|set_option|omit|include|variable|attribute)\b[^\n]*?\bin\s+)+(?=@\[|\w)", b[i:])
        if k:
            i += k.end()
        i = attr_end(b, i)
        d = re.match(MOD + KW + r"(?![\w.'])", b[i:])
        if d:
            if not re.match(r"(?:private|public)\b", d.group(0)):
                ins.append((i, "private "))
            continue
        if re.match(NOTATION + r"(?![\w.'])", b[i:]) and i == m.end() == m.start():
            ins.append((i, "local "))
    out, last = [], 0
    for i, t in sorted(set(ins)):
        out += [src[last:i], t]
        last = i
    return "".join(out + [src[last:]])


def open_scopes(src):
    """`(is_namespace, name)` for each scope still open at the end of `src`; `name` may be None."""
    st = []
    for m in re.finditer(r"^[ \t]*(?:noncomputable[ \t]+)?(namespace|section|end|mutual)\b[ \t]*([^\s]*)", blank(src), re.M):
        kind, n = m.groups()
        if kind == "namespace":
            st += [(True, x) for x in n.split(".")]
        elif kind == "end":
            for _ in range(n.count(".") + 1):
                if st:
                    st.pop()
        else:
            st += [(False, x) for x in n.split(".")] if n else [(False, None)]
    return st


def explicit_args(sig):
    """Names of the explicit binders at the start of a theorem signature (comments blanked)."""
    args, i = [], 0
    pairs = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    while True:
        while i < len(sig) and sig[i].isspace():
            i += 1
        if i >= len(sig) or sig[i] not in pairs:
            return args
        j, depth = i, 0
        while True:
            depth += (sig[j] in "({[⦃⟨") - (sig[j] in ")}]⦄⟩")
            j += 1
            if depth == 0:
                break
        if sig[i] == "(":
            names = re.split(r":(?!=)", sig[i + 1:j - 1], maxsplit=1)[0].split()
            args += ["(by assumption)" if x == "_" else x for x in names]
        i = j


def link(name):
    head, imps, body = split_imports(read(f"{ROOT}/Solutions/Sol_{name}.lean"))
    shead, simps, sbody = split_imports(read(f"{ROOT}/Theorems/Thm_{name}.lean"))
    for short, name_ in FIXES.get(name, []):
        body = re.sub(r"(?<![\w'.])" + re.escape(short) + r"(?![\w'])", name_, body)
    b = blank(sbody)
    # A helper with the name of the theorem itself would clash with the final statement.
    own = re.findall(r"^\s*(?:theorem|lemma)\s+(?:[^\s:({\[.]+\.)*([^\s:({\[.]+)", b, re.M)[-1]
    if re.search(r"^\s*" + MOD + r"(?:theorem|lemma)\s+(?:[\w.]+\.)?" + re.escape(own) + r"(?![\w'.])", blank(body), re.M):
        body = re.sub(r"(?<![\w'])" + re.escape(own) + r"(?![\w'])", own + "_proof", body)
    m = list(re.finditer(r":=\s*(?:by\s+)?sorry\b", b))
    if len(m) != 1:
        raise SystemExit(f"{name}: {len(m)} sorries in the stub")
    m = m[0]
    d = list(re.finditer(r"^\s*(?:theorem|lemma)\s+[^\s:({\[]+?(?:\.\{[^}]*\})?(?=[\s:({\[])", b, re.M))[-1]
    sol = re.search(r"\b(?:theorem|lemma)\s+(_root_\.)?solution\b", blank(body))
    spaces = [] if sol.group(1) else [x for ns, x in open_scopes(body[:sol.start()]) if ns]
    sol = ".".join(["_root_"] + spaces + ["solution"])
    call = " ".join([sol] + explicit_args(b[d.end():m.start()]))
    stmt = sbody[:m.start()] + ":= by\n  first\n  | exact " + call + \
        f"\n  | (apply {sol} <;> assumption)" + sbody[m.end():]
    limit = f"\nset_option maxHeartbeats {HEARTBEATS[name]}\n" if name in HEARTBEATS else ""
    mods = list(dict.fromkeys(imps + simps))
    closing = "".join("end\n" if x is None else f"end {x}\n" for _, x in reversed(open_scopes(body)))
    return (f"{head}\n\n" if head else "") + "\n".join("import " + x for x in mods) + \
        "\n\nsection\n" + limit + privatize(body).rstrip() + "\n\n" + closing + "end\n\n" + stmt.strip() + "\n"


def main():
    out = sys.argv[1]
    os.makedirs(f"{out}/Theorems", exist_ok=True)
    over = f"{ROOT}/scripts/link_overrides"
    names = sorted(f[4:-5] for f in os.listdir(f"{ROOT}/Solutions") if f.endswith(".lean"))
    for n in names:
        p = f"{over}/Thm_{n}.lean"
        s = read(p) if os.path.exists(p) else link(n)
        q = f"{out}/Theorems/Thm_{n}.lean"
        if not os.path.exists(q) or read(q) != s:
            with open(q, "w", encoding="utf8", newline="\n") as f:
                f.write(s)
    print(f"linked {len(names)} theorems")


if __name__ == "__main__":
    main()
