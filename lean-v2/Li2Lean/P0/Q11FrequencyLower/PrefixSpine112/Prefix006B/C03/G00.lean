/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6417 5120 154027 122880 59828022741 10000000000 52424232348730154483739091707)
    (Row.mk 154027 122880 77023 61440 59828022741 10000000000 26213920752008717493135678515)
    (Row.mk 77023 61440 10271 8192 59828022741 10000000000 3495430043010437173724760583)
    (Row.mk 10271 8192 38521 30720 59837035317 10000000000 13108764943037610956195272318)
    (Row.mk 38521 30720 154103 122880 59837035317 10000000000 52438668885002014309501712260)
    (Row.mk 154103 122880 25687 20480 59837035317 10000000000 8740379663952364818513773319) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
end
