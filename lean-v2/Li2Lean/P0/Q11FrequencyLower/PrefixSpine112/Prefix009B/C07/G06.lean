/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33287 20480 199741 122880 60358318527 10000000000 61072728181095579913937976194)
    (Row.mk 199741 122880 2497 1536 60358318527 10000000000 763453877376276862183851372)
    (Row.mk 2497 1536 66593 40960 60358318527 10000000000 20359964063386621128446145783)
    (Row.mk 66593 40960 99899 61440 60360036607 10000000000 30541737090635148728482403302)
    (Row.mk 99899 61440 199817 122880 60360036607 10000000000 61087056163435025127536582546)
    (Row.mk 199817 122880 16653 10240 60360036607 10000000000 5090886511387968330160696639) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
end
