/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30361 20480 36437 24576 61607064229 10000000000 11551781564166738547423904156)
    (Row.mk 36437 24576 45551 30720 61607064229 10000000000 14440624706062894591650142789)
    (Row.mk 45551 30720 60741 40960 61607064229 10000000000 19255363272363461240264886711)
    (Row.mk 60741 40960 91121 61440 30799842393 5000000000 28884840399676040801393642101)
    (Row.mk 91121 61440 182261 122880 30799842393 5000000000 57773271771038644319364007229)
    (Row.mk 182261 122880 1519 1024 30799842393 5000000000 481473856101267030676402520) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
end
