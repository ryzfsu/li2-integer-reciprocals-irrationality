/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25877 20480 155281 122880 7502846133 1250000000 52662406382993683403585192609)
    (Row.mk 155281 122880 7765 6144 7502846133 1250000000 2633300730536600081748602381)
    (Row.mk 7765 6144 51773 40960 7502846133 1250000000 17556540941504414388127991136)
    (Row.mk 51773 40960 77669 61440 60031443953 10000000000 26336615512170138124276712635)
    (Row.mk 77669 61440 155357 122880 60031443953 10000000000 52676839210215968347255139131)
    (Row.mk 155357 122880 3237 2560 60031443953 10000000000 1097509320461316377574721940) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C05
end
