/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31501 20480 37805 24576 60426042679 10000000000 11810200062002386103023138252)
    (Row.mk 37805 24576 47261 30720 60426042679 10000000000 14763646907180512888065159505)
    (Row.mk 47261 30720 63021 40960 60426042679 10000000000 19686058312510802366803710250)
    (Row.mk 63021 40960 94541 61440 1888201929 312500000 29530881118222400521613993148)
    (Row.mk 94541 61440 189101 122880 1888201929 312500000 59065349525461036821164211293)
    (Row.mk 189101 122880 197 128 1888201929 312500000 61530142504773872324586047) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
end
