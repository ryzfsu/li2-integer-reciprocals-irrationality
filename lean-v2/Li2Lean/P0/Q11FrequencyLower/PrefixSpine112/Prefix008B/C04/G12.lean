/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15323 10240 36779 24576 7661179067 1250000000 11616411197946112411599011575)
    (Row.mk 36779 24576 91957 61440 7661179067 1250000000 29042823024437197305083712149)
    (Row.mk 91957 61440 61311 40960 7661179067 1250000000 19363078699204909957469449105)
    (Row.mk 61311 40960 11497 7680 306363957 50000000 3630801633497093537867683435)
    (Row.mk 11497 7680 183971 122880 306363957 50000000 58096416163892623089421480574)
    (Row.mk 183971 122880 6133 4096 306363957 50000000 1936666872714467903989064449) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
end
