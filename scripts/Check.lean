import Lean

/-!
Checks that the separate proof files compose to a proof of the main theorem.

    lake build && lake env lean --run scripts/Check.lean

Every file `Solutions/Sol_X.lean` was compiled on its own against `sorry` stubs. This script reads the
compiled files and checks, for every theorem `X`:

* the stub `Theorems/Thm_X.lean` declares one theorem, and no axiom;
* `solution` in `Solutions/Sol_X.lean` (possibly in a namespace) is a theorem whose type is the type of the stub,
  or gives it for some choice of universe levels;
* nothing in `Solutions/Sol_X.lean` uses `sorry` or declares an axiom, and nothing in it
  redefines a definition (of Mathlib or of this repository) on which the statement of `X` depends;
* every stub it imports has a solution too, and the dependency graph has no cycle.

The definition files must not use `sorry` or declare axioms.
-/

open Lean

def mainStub : Name := `Theorems.Thm_BirkhoffGlobalSection_birkhoff_retrograde_global_section

def readMod (m : Name) : IO ModuleData := do
  let p := (System.mkFilePath (".lake/build/lib/lean".splitOn "/")) / (m.toString.replace "." "/" ++ ".olean")
  return (← readModuleData p).1

def solutionOf (stub : Name) : Name :=
  .str `Solutions ("Sol_" ++ (stub.getString!.drop 4).toString)

def usesSorry (c : ConstantInfo) : Bool :=
  c.type.getUsedConstants.contains ``sorryAx ||
    (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx)

def isAxiom : ConstantInfo → Bool
  | .axiomInfo _ => true
  | _ => false

def sameType (a b : ConstantInfo) : Bool :=
  a.levelParams.length == b.levelParams.length &&
    a.type.instantiateLevelParams a.levelParams (b.levelParams.map mkLevelParam) == b.type

/-- A statement that is not syntactically the stub's: solution module, its constants, `solution`, the stub. -/
structure Pending where
  sol : Name
  consts : Array ConstantInfo
  proof : ConstantInfo
  thm : ConstantInfo

/-- Adds the auxiliary constants of a solution file that `e` mentions. Definitions are added with their
values, and checked by the kernel. Theorems (such as `solution._proof_1`) are added as axioms with the same
type, which is enough to compare types because proofs are irrelevant. Anything else is refused. -/
partial def addAux (consts : Array ConstantInfo) (env : Environment) (e : Expr) :
    Except String Environment := do
  let mut env := env
  for n in e.getUsedConstants do
    if env.contains n then continue
    let add (env : Environment) (decl : Declaration) : Except String Environment :=
      match env.addDeclCore 0 0 decl none with
      | .ok env' => pure env'
      | .error _ => throw s!"cannot add {n}"
    match consts.find? (·.name == n) with
    | some (.thmInfo t) =>
      env ← addAux consts env t.type
      env ← add env (.axiomDecl { name := n, levelParams := t.levelParams, type := t.type, isUnsafe := false })
    | some (.defnInfo d) =>
      env ← addAux consts env d.type
      env ← addAux consts env d.value
      env ← add env (.defnDecl d)
    | _ => throw s!"{n} is not a shared constant, or an auxiliary definition or theorem"
  return env

/-- Is the statement of the stub an instance, for some universe levels, of the type of `solution`? The
levels are found by unification, and the kernel then checks the two types. -/
def provesStatement (env : Environment) (p : Pending) : IO (Except String Bool) := do
  match addAux p.consts env p.proof.type with
  | .error e => return .error e
  | .ok env =>
    let ty (ls : List Level) := p.proof.type.instantiateLevelParams p.proof.levelParams ls
    let check (ls : List Level) : Bool := (Kernel.isDefEq env {} (ty ls) p.thm.type).toOption.getD false
    if p.proof.levelParams.length == p.thm.levelParams.length &&
        check (p.thm.levelParams.map mkLevelParam) then return .ok true
    let find : MetaM (Option (List Level)) := do
      let ls ← Meta.mkFreshLevelMVars p.proof.levelParams.length
      unless ← Meta.isDefEq (ty ls) p.thm.type do return none
      let ls ← ls.mapM instantiateLevelMVars
      return if ls.any (·.hasMVar) then none else some ls
    let (r, _) ← find.run'.toIO { fileName := "", fileMap := default } { env }
    return .ok (r.any check)

/-- All constants that the expressions depend on. -/
partial def reach (env : Environment) (seen : NameSet) (es : List Expr) : NameSet := Id.run do
  let mut seen := seen
  let mut todo := es
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    for n in e.getUsedConstants do
      if seen.contains n then continue
      seen := seen.insert n
      if let some c := env.find? n then
        todo := c.type :: todo
        unless c.isTheorem do
          if let some v := c.value? (allowOpaque := true) then todo := v :: todo
        if let .inductInfo i := c then
          for k in i.ctors do todo := mkConst k :: todo
  return seen

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut errors : Array String := #[]
  let mut defMods : NameSet := {}
  let mut done : NameSet := {}
  let mut deps : NameMap (Array Name) := {}
  let mut todo := #[]
  for f in ← System.FilePath.readDir "Theorems" do
    if f.path.extension == some "lean" then todo := todo.push (.str `Theorems (f.path.fileStem.getD ""))
  unless todo.contains mainStub do errors := errors.push "the main theorem is missing"
  let mut defTodo : Array Name := #[]
  let mut own : Array (Name × ConstantInfo × Array Name) := #[]
  let mut pending : Array Pending := #[]
  while !todo.isEmpty do
    let stub := todo.back!
    todo := todo.pop
    if done.contains stub then continue
    done := done.insert stub
    let sol := solutionOf stub
    let sd ← readMod stub
    let pd ← readMod sol
    let thms := sd.constants.filter usesSorry
    if thms.size != 1 || sd.constants.any isAxiom then
      errors := errors.push s!"{stub}: expected one stubbed theorem and no axiom"
      continue
    let thm := thms[0]!
    for c in pd.constants do
      if usesSorry c then errors := errors.push s!"{sol}: {c.name} uses sorry"
      if isAxiom c then errors := errors.push s!"{sol}: {c.name} is an axiom"
    -- `solution` may be declared inside a namespace.
    match pd.constants.filter (fun c => !c.name.hasMacroScopes && !isPrivateName c.name &&
        c.name.componentsRev.head? == some `solution) with
    | #[.thmInfo s] =>
      unless sameType (.thmInfo s) thm do
        pending := pending.push ⟨sol, pd.constants, .thmInfo s, thm⟩
    | _ => errors := errors.push s!"{sol}: expected one theorem `solution`"
    -- Theorems are left out: Lean generates some for shared definitions (`foo.eq_1`), and they cannot
    -- change what a statement means.
    own := own.push (sol, thm, (pd.constants.filter (!·.isTheorem)).map (·.name))
    let mut ds := #[]
    for i in pd.imports ++ sd.imports do
      match i.module.getRoot with
      | `Theorems => ds := ds.push i.module
      | `Definitions => defTodo := defTodo.push i.module
      | `Solutions => errors := errors.push s!"{sol}: imports {i.module}"
      | _ => pure ()
    deps := deps.insert stub ds
    todo := todo ++ ds
  while !defTodo.isEmpty do
    let d := defTodo.back!
    defTodo := defTodo.pop
    if defMods.contains d then continue
    defMods := defMods.insert d
    let md ← readMod d
    for c in md.constants do
      if usesSorry c || isAxiom c then errors := errors.push s!"{d}: {c.name} uses sorry or is an axiom"
    for i in md.imports do
      if i.module.getRoot == `Definitions then defTodo := defTodo.push i.module
      if i.module.getRoot == `Theorems then errors := errors.push s!"{d}: imports {i.module}"
  let env ← importModules ((done.toArray.push `Mathlib).map ({ module := · })) {}
  let mut copies := 0
  for (sol, thm, names) in own do
    let clash := names.filter env.contains
    unless clash.isEmpty do
      copies := copies + 1
      let used := reach env {} [thm.type]
      for n in clash do
        if used.contains n then errors := errors.push s!"{sol}: redefines {n}, which the statement uses"
  for p in pending do
    match ← provesStatement env p with
    | .ok true => pure ()
    | .ok false => errors := errors.push s!"{p.sol}: the type of `solution` is not the statement of {p.thm.name}"
    | .error e => errors := errors.push s!"{p.sol}: {e}"
  -- Remove theorems whose dependencies are all removed; a cycle would leave something behind.
  let mut ok : NameSet := {}
  let mut progress := true
  while progress do
    progress := false
    for (n, ds) in deps do
      if !ok.contains n && ds.all ok.contains then
        ok := ok.insert n
        progress := true
  for (n, _) in deps do
    unless ok.contains n do errors := errors.push s!"{n}: on or above a dependency cycle"
  for e in errors do IO.eprintln s!"error: {e}"
  IO.println s!"{done.size} theorems, {defMods.size} definition files, {pending.size} statements compared by the kernel, {copies} files with a private copy of a definition that their statement does not use, {errors.size} errors"
  return if errors.isEmpty then 0 else 1
