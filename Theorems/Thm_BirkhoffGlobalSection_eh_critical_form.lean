import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCriticalForm
import Definitions.Def_BirkhoffGlobalSection_EHCertificate
import Theorems.Thm_BirkhoffGlobalSection_eh_check_subdivide
import Theorems.Thm_BirkhoffGlobalSection_eh_critical_form_of_subdivision
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_00
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_01
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_02
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_03
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_04
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_05
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_06
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_07
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_08
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_09
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_10
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_11
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_12
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_13
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_14
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_15
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_16
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_17
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_18
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_19
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_20
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_21
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_22
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_23
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_24
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_25
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_26
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_27
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_28
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_29
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_30
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_31
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_32
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_33
import Theorems.Thm_BirkhoffGlobalSection_eh_check_range_34

section




namespace BirkhoffGlobalSection

open EHForm EHCheck

private theorem eh_tree1 : ∃ T : EHCheck.T, EHCheck.chk1 T 8388608 8388608 8388608 8388608 10485760 10485760 = true :=
  ((eh_check_subdivide _ _ _ 8388608 8388608 8388608 8388608 10485760 10485760 4194304 12582912 4194304).1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 4194304 4194304 8388608 8388608 10485760 10485760 2097152 6291456 2097152).1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 2097152 2097152 8388608 8388608 10485760 10485760 5242880 15728640 5242880).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 2097152 2097152 8388608 8388608 5242880 5242880 2621440 7864320 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 2097152 2097152 8388608 8388608 2621440 2621440 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 2097152 2097152 4194304 4194304 2621440 2621440 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_32.2.2.2
    eh_check_range_10.2.1)
    ((eh_check_subdivide _ _ _ 2097152 2097152 12582912 4194304 2621440 2621440 1310720 3932160 1310720).2.2 rfl rfl rfl
    eh_check_range_21.2.1
    ((eh_check_subdivide _ _ _ 2097152 2097152 12582912 4194304 3932160 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_27.2.2
    eh_check_range_28.2.2)))
    ((eh_check_subdivide _ _ _ 2097152 2097152 8388608 8388608 7864320 2621440 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 2097152 2097152 4194304 4194304 7864320 2621440 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_19.2.2
    eh_check_range_22.2.1)
    ((eh_check_subdivide _ _ _ 2097152 2097152 12582912 4194304 7864320 2621440 6553600 9175040 1310720).2.2 rfl rfl rfl
    eh_check_range_05.2.1
    eh_check_range_24.2.1)))
    ((eh_check_subdivide _ _ _ 2097152 2097152 8388608 8388608 15728640 5242880 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 2097152 2097152 4194304 4194304 15728640 5242880 2097152 6291456 2097152).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 2097152 2097152 2097152 2097152 15728640 5242880 1048576 3145728 1048576).1 rfl rfl rfl
    eh_check_range_07.1
    eh_check_range_11.2.2)
    eh_check_range_20.2.1)
    ((eh_check_subdivide _ _ _ 2097152 2097152 12582912 4194304 15728640 5242880 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_20.2.2
    eh_check_range_16.2.2)))
    ((eh_check_subdivide _ _ _ 6291456 2097152 8388608 8388608 10485760 10485760 5242880 15728640 5242880).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 6291456 2097152 8388608 8388608 5242880 5242880 2621440 7864320 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 6291456 2097152 8388608 8388608 2621440 2621440 4194304 12582912 4194304).2.1 rfl rfl rfl
    eh_check_range_06.1
    ((eh_check_subdivide _ _ _ 6291456 2097152 12582912 4194304 2621440 2621440 1310720 3932160 1310720).2.2 rfl rfl rfl
    eh_check_range_03.2.1
    ((eh_check_subdivide _ _ _ 6291456 2097152 12582912 4194304 3932160 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_18.2.2
    eh_check_range_04.2.1)))
    ((eh_check_subdivide _ _ _ 6291456 2097152 8388608 8388608 7864320 2621440 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 6291456 2097152 4194304 4194304 7864320 2621440 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_29.2.1
    eh_check_range_24.1)
    ((eh_check_subdivide _ _ _ 6291456 2097152 12582912 4194304 7864320 2621440 6553600 9175040 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 6291456 2097152 12582912 4194304 6553600 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_33.2.1
    eh_check_range_23.2.1)
    eh_check_range_05.1)))
    ((eh_check_subdivide _ _ _ 6291456 2097152 8388608 8388608 15728640 5242880 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 6291456 2097152 4194304 4194304 15728640 5242880 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_19.1
    eh_check_range_15.2.2)
    ((eh_check_subdivide _ _ _ 6291456 2097152 12582912 4194304 15728640 5242880 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_27.1
    eh_check_range_06.2))))
    ((eh_check_subdivide _ _ _ 12582912 4194304 8388608 8388608 10485760 10485760 10485760 14680064 2097152).1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 8388608 8388608 10485760 10485760 5242880 15728640 5242880).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 8388608 8388608 5242880 5242880 2621440 7864320 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 8388608 8388608 2621440 2621440 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 4194304 4194304 2621440 2621440 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_09.2.2
    eh_check_range_17.2.1)
    ((eh_check_subdivide _ _ _ 10485760 2097152 12582912 4194304 2621440 2621440 1310720 3932160 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 12582912 4194304 1310720 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_21.1
    eh_check_range_09.1)
    ((eh_check_subdivide _ _ _ 10485760 2097152 12582912 4194304 3932160 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_15.2.1
    eh_check_range_01.2.1)))
    ((eh_check_subdivide _ _ _ 10485760 2097152 8388608 8388608 7864320 2621440 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 4194304 4194304 7864320 2621440 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_23.1
    eh_check_range_14.1)
    ((eh_check_subdivide _ _ _ 10485760 2097152 12582912 4194304 7864320 2621440 6553600 9175040 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 12582912 4194304 6553600 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_17.2.2
    eh_check_range_00.1)
    ((eh_check_subdivide _ _ _ 10485760 2097152 12582912 4194304 9175040 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_21.2.2
    ((eh_check_subdivide _ _ _ 10485760 2097152 14680064 2097152 9175040 1310720 9437184 11534336 1048576).1 rfl rfl rfl
    eh_check_range_33.2.2.1
    eh_check_range_14.2.1)))))
    ((eh_check_subdivide _ _ _ 10485760 2097152 8388608 8388608 15728640 5242880 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 4194304 4194304 15728640 5242880 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_28.1
    eh_check_range_10.2.2)
    ((eh_check_subdivide _ _ _ 10485760 2097152 12582912 4194304 15728640 5242880 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_11.2.1
    ((eh_check_subdivide _ _ _ 10485760 2097152 14680064 2097152 15728640 5242880 13107200 18350080 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 10485760 2097152 14680064 2097152 13107200 2621440 9437184 11534336 1048576).1 rfl rfl rfl
    eh_check_range_16.2.1
    ((eh_check_subdivide _ _ _ 11534336 1048576 14680064 2097152 13107200 2621440 13631488 15728640 1048576).2.1 rfl rfl rfl
    eh_check_range_12.2.2
    eh_check_range_07.2))
    eh_check_range_05.2.2))))
    ((eh_check_subdivide _ _ _ 14680064 2097152 8388608 8388608 10485760 10485760 5242880 15728640 5242880).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 8388608 8388608 5242880 5242880 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 4194304 4194304 5242880 5242880 2097152 6291456 2097152).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 2097152 2097152 5242880 5242880 2621440 7864320 2621440).2.2 rfl rfl rfl
    eh_check_range_30.1
    eh_check_range_09.2.1)
    ((eh_check_subdivide _ _ _ 14680064 2097152 6291456 2097152 5242880 5242880 2621440 7864320 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 6291456 2097152 2621440 2621440 13631488 15728640 1048576).1 rfl rfl rfl
    eh_check_range_33.1
    eh_check_range_28.2.1)
    ((eh_check_subdivide _ _ _ 14680064 2097152 6291456 2097152 7864320 2621440 6553600 9175040 1310720).2.2 rfl rfl rfl
    eh_check_range_14.2.2
    eh_check_range_27.2.1)))
    ((eh_check_subdivide _ _ _ 14680064 2097152 12582912 4194304 5242880 5242880 2621440 7864320 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 12582912 4194304 2621440 2621440 1310720 3932160 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 12582912 4194304 1310720 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_03.1
    ((eh_check_subdivide _ _ _ 14680064 2097152 14680064 2097152 1310720 1310720 13631488 15728640 1048576).1 rfl rfl rfl
    eh_check_range_13.2.2
    eh_check_range_08.1))
    ((eh_check_subdivide _ _ _ 14680064 2097152 12582912 4194304 3932160 1310720 10485760 14680064 2097152).2.1 rfl rfl rfl
    eh_check_range_00.2
    ((eh_check_subdivide _ _ _ 14680064 2097152 14680064 2097152 3932160 1310720 13631488 15728640 1048576).1 rfl rfl rfl
    eh_check_range_01.1
    ((eh_check_subdivide _ _ _ 15728640 1048576 14680064 2097152 3932160 1310720 3276800 4587520 655360).2.2 rfl rfl rfl
    eh_check_range_08.2
    ((eh_check_subdivide _ _ _ 15728640 1048576 14680064 2097152 4587520 655360 13631488 15728640 1048576).2.1 rfl rfl rfl
    eh_check_range_34.2.1
    eh_check_range_13.2.1)))))
    ((eh_check_subdivide _ _ _ 14680064 2097152 12582912 4194304 7864320 2621440 10485760 14680064 2097152).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 10485760 2097152 7864320 2621440 6553600 9175040 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 10485760 2097152 6553600 1310720 13631488 15728640 1048576).1 rfl rfl rfl
    eh_check_range_32.2.1
    eh_check_range_15.1)
    ((eh_check_subdivide _ _ _ 14680064 2097152 10485760 2097152 9175040 1310720 13631488 15728640 1048576).1 rfl rfl rfl
    eh_check_range_32.2.2.1
    eh_check_range_10.1))
    ((eh_check_subdivide _ _ _ 14680064 2097152 14680064 2097152 7864320 2621440 6553600 9175040 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 14680064 2097152 6553600 1310720 13631488 15728640 1048576).1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 13631488 1048576 14680064 2097152 6553600 1310720 13631488 15728640 1048576).2.1 rfl rfl rfl
    eh_check_range_31.2.2.1
    eh_check_range_04.1)
    ((eh_check_subdivide _ _ _ 15728640 1048576 14680064 2097152 6553600 1310720 13631488 15728640 1048576).2.1 rfl rfl rfl
    eh_check_range_02.1
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 6553600 1310720 5898240 7208960 655360).2.2 rfl rfl rfl
    eh_check_range_18.1
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 7208960 655360 15204352 16252928 524288).1 rfl rfl rfl
    eh_check_range_34.2.2
    eh_check_range_25.2.1))))
    ((eh_check_subdivide _ _ _ 14680064 2097152 14680064 2097152 9175040 1310720 13631488 15728640 1048576).1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 13631488 1048576 14680064 2097152 9175040 1310720 13631488 15728640 1048576).2.1 rfl rfl rfl
    eh_check_range_24.2.2
    ((eh_check_subdivide _ _ _ 13631488 1048576 15728640 1048576 9175040 1310720 8519680 9830400 655360).2.2 rfl rfl rfl
    eh_check_range_26.2.1
    eh_check_range_19.2.1))
    ((eh_check_subdivide _ _ _ 15728640 1048576 14680064 2097152 9175040 1310720 13631488 15728640 1048576).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 15728640 1048576 13631488 1048576 9175040 1310720 8519680 9830400 655360).2.2 rfl rfl rfl
    eh_check_range_23.2.2
    eh_check_range_13.1)
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 9175040 1310720 8519680 9830400 655360).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 8519680 655360 15204352 16252928 524288).1 rfl rfl rfl
    eh_check_range_30.2.1
    ((eh_check_subdivide _ _ _ 16252928 524288 15728640 1048576 8519680 655360 15204352 16252928 524288).2.1 rfl rfl rfl
    eh_check_range_34.1
    eh_check_range_20.1))
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 9830400 655360 15204352 16252928 524288).1 rfl rfl rfl
    eh_check_range_18.2.1
    ((eh_check_subdivide _ _ _ 16252928 524288 15728640 1048576 9830400 655360 15204352 16252928 524288).2.1 rfl rfl rfl
    eh_check_range_25.1
    ((eh_check_subdivide _ _ _ 16252928 524288 16252928 524288 9830400 655360 9502720 10158080 327680).2.2 rfl rfl rfl
    eh_check_range_29.1
    eh_check_range_12.2.1))))))))))
    ((eh_check_subdivide _ _ _ 14680064 2097152 8388608 8388608 15728640 5242880 4194304 12582912 4194304).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 4194304 4194304 15728640 5242880 2097152 6291456 2097152).2.1 rfl rfl rfl
    eh_check_range_31.1
    eh_check_range_31.2.1)
    ((eh_check_subdivide _ _ _ 14680064 2097152 12582912 4194304 15728640 5242880 10485760 14680064 2097152).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 10485760 2097152 15728640 5242880 13107200 18350080 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 14680064 2097152 10485760 2097152 13107200 2621440 13631488 15728640 1048576).1 rfl rfl rfl
    eh_check_range_30.2.2
    eh_check_range_29.2.2)
    eh_check_range_01.2.2.2)
    ((eh_check_subdivide _ _ _ 14680064 2097152 14680064 2097152 15728640 5242880 13631488 15728640 1048576).1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 13631488 1048576 14680064 2097152 15728640 5242880 13107200 18350080 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 13631488 1048576 14680064 2097152 13107200 2621440 13631488 15728640 1048576).2.1 rfl rfl rfl
    eh_check_range_16.1
    ((eh_check_subdivide _ _ _ 13631488 1048576 15728640 1048576 13107200 2621440 11796480 14417920 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 13631488 1048576 15728640 1048576 11796480 1310720 11141120 12451840 655360).2.2 rfl rfl rfl
    eh_check_range_22.1
    eh_check_range_31.2.2.2)
    eh_check_range_33.2.2.2))
    eh_check_range_02.2.2)
    ((eh_check_subdivide _ _ _ 15728640 1048576 14680064 2097152 15728640 5242880 13107200 18350080 2621440).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 15728640 1048576 14680064 2097152 13107200 2621440 13631488 15728640 1048576).2.1 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 15728640 1048576 13631488 1048576 13107200 2621440 11796480 14417920 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 15728640 1048576 13631488 1048576 11796480 1310720 11141120 12451840 655360).2.2 rfl rfl rfl
    eh_check_range_12.1
    eh_check_range_22.2.2)
    eh_check_range_03.2.2)
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 13107200 2621440 11796480 14417920 1310720).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 11796480 1310720 11141120 12451840 655360).2.2 rfl rfl rfl
    ((eh_check_subdivide _ _ _ 15728640 1048576 15728640 1048576 11141120 655360 15204352 16252928 524288).1 rfl rfl rfl
    eh_check_range_26.1
    ((eh_check_subdivide _ _ _ 16252928 524288 15728640 1048576 11141120 655360 15204352 16252928 524288).2.1 rfl rfl rfl
    eh_check_range_02.2.1
    eh_check_range_17.1))
    eh_check_range_11.1)
    eh_check_range_04.2.2))
    eh_check_range_01.2.2.1)))))))

private theorem eh_tree2 : ∃ T : EHCheck.T, EHCheck.chk2 T 3358720 3358720 8388608 8388608 83886080 83886080 = true :=
  ((eh_check_subdivide _ _ _ 3358720 3358720 8388608 8388608 83886080 83886080 1679360 5038080 1679360).1 rfl rfl rfl
    eh_check_range_26.2.2
    ((eh_check_subdivide _ _ _ 5038080 1679360 8388608 8388608 83886080 83886080 4198400 5877760 839680).1 rfl rfl rfl
    eh_check_range_32.1
    eh_check_range_25.2.2))

private theorem eh_critical_form_aux (h m k a b : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (hm : m * q0 h = h * ww h) (hk : k * q0 h = kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b :=
  eh_critical_form_of_subdivision eh_tree1 eh_tree2 h m k a b h0 h1 hm hk hp hN

end BirkhoffGlobalSection

open BirkhoffGlobalSection

open EHForm

private theorem solution (h m k a b : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (hm : m * q0 h = h * ww h) (hk : k * q0 h = kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b :=
  BirkhoffGlobalSection.eh_critical_form_aux h m k a b h0 h1 hm hk hp hN

end

namespace BirkhoffGlobalSection

open EHForm

/-- The inequalities `CritForm` hold at all positions of the critical level in the region `Pos`, for all values
`0 ≤ h < 1` of the parameter. -/
theorem eh_critical_form (h m k a b : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (hm : m * q0 h = h * ww h) (hk : k * q0 h = kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b := by
  first
  | exact _root_.solution h m k a b h0 h1 hm hk hp hN
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
