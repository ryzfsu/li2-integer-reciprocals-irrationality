/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5733 5120 137611 122880 1133024813 200000000 49300299837976307481074020611)
    (Row.mk 137611 122880 13763 12288 1133024813 200000000 4930392240425522450591169012)
    (Row.mk 13763 12288 45883 40960 1133024813 200000000 16435848317840896071226555872)
    (Row.mk 45883 40960 34417 30720 7083018317 1250000000 12327791871445611936159326992)
    (Row.mk 34417 30720 137687 122880 7083018317 1250000000 49314790001038251119837340858)
    (Row.mk 137687 122880 22951 20480 7083018317 1250000000 8219735416548974206924972325) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
end
