/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7913 10240 18995 24576 21812607519 5000000000 8223982214558147818219929696)
    (Row.mk 18995 24576 47497 61440 21812607519 5000000000 20561791966560739323203956674)
    (Row.mk 47497 61440 31671 40960 21812607519 5000000000 13709085588045220435704898215)
    (Row.mk 31671 40960 11879 15360 43647261771 10000000000 5141366195730142579319567821)
    (Row.mk 11879 15360 95051 122880 43647261771 10000000000 41134602338245767322514521939)
    (Row.mk 95051 122880 3169 4096 43647261771 10000000000 1371275836045246306618340167) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
end
