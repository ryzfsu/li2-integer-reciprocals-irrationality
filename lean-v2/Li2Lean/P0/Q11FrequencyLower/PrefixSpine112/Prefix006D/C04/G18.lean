/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27017 20480 162121 122880 30473404723 5000000000 53960488045449798876027306884)
    (Row.mk 162121 122880 8107 6144 30473404723 5000000000 2698204571401450690119179028)
    (Row.mk 8107 6144 54053 40960 30473404723 5000000000 17989231599211436172682062680)
    (Row.mk 54053 40960 81089 61440 3809591249 625000000 26985649077134140808486167221)
    (Row.mk 81089 61440 162197 122880 3809591249 625000000 53974901497933530989839088829)
    (Row.mk 162197 122880 6759 5120 3809591249 625000000 2249104367859693909345181878) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
end
