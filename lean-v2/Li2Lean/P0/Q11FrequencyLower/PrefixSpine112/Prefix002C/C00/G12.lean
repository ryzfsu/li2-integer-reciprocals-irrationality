/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8179 10240 98167 122880 22419584667 5000000000 41736546361320536211209357326)
    (Row.mk 98167 122880 49093 61440 22419584667 5000000000 20870107202227812748781461225)
    (Row.mk 49093 61440 6547 8192 22419584667 5000000000 2782925494636956220093926989)
    (Row.mk 6547 8192 6139 7680 2803779311 625000000 2609221900414004975080652358)
    (Row.mk 6139 7680 98243 122880 2803779311 625000000 41751218365672221722350992278)
    (Row.mk 98243 122880 16377 20480 2803779311 625000000 6959147716117692389591568167) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
end
