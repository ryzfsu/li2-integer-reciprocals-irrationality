/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 351 512 84259 122880 39226983747 10000000000 39043497856700620577337890502)
    (Row.mk 84259 122880 42139 61440 39226983747 10000000000 19523594297581629156610579326)
    (Row.mk 42139 61440 28099 40960 39226983747 10000000000 13016959766459790017117506806)
    (Row.mk 28099 40960 21079 30720 2453236717 625000000 9763642492339666201606243930)
    (Row.mk 21079 30720 16867 24576 2453236717 625000000 7811652121022169566681810871)
    (Row.mk 16867 24576 14059 20480 2453236717 625000000 6510325201107603438235667925) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
end
