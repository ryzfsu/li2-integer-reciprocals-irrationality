/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2563 2048 153799 122880 7473977629 1250000000 52380921380661939300743893710)
    (Row.mk 153799 122880 76909 61440 7473977629 1250000000 26192265352977643668664789984)
    (Row.mk 76909 61440 51279 40960 7473977629 1250000000 17462713339021785323702647921)
    (Row.mk 51279 40960 601 480 59800894143 10000000000 204655270757793267561568155)
    (Row.mk 601 480 30775 24576 59800894143 10000000000 10479071719349475877151879633)
    (Row.mk 30775 24576 25649 20480 59800894143 10000000000 8733161310887532382774669204) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
end
