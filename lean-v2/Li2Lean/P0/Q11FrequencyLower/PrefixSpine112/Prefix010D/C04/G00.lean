/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2293 1280 220147 122880 19708677 3200000 64914954323948808347278159433)
    (Row.mk 220147 122880 110083 61440 19708677 3200000 32459263778940947917518959312)
    (Row.mk 110083 61440 14679 8192 19708677 3200000 4328140052290857545614347074)
    (Row.mk 14679 8192 55051 30720 30797093411 5000000000 16231418500848235197892971429)
    (Row.mk 55051 30720 220223 122880 30797093411 5000000000 64929247214973358780457224163)
    (Row.mk 220223 122880 36707 20480 30797093411 5000000000 10822136736517557833480755217) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
end
