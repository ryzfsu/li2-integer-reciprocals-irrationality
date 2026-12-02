/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15161 20480 18197 24576 8409522927 2000000000 8069589671078448589706844387)
    (Row.mk 18197 24576 22751 30720 8409522927 2000000000 10087906887699812065662788041)
    (Row.mk 22751 30720 30341 40960 8409522927 2000000000 13451768905058253701057030500)
    (Row.mk 30341 40960 45521 61440 42070637479 10000000000 20179492924263634026567885743)
    (Row.mk 45521 61440 91061 122880 42070637479 10000000000 40362664950865252529767958522)
    (Row.mk 91061 122880 759 1024 42070637479 10000000000 336386200184976623216494696) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
end
