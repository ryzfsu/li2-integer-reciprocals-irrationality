/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11941 10240 143311 122880 1446987289 250000000 50386323098659655121911087540)
    (Row.mk 143311 122880 14333 12288 1446987289 250000000 5038994072480185568807671301)
    (Row.mk 14333 12288 47783 40960 1446987289 250000000 16797852778336324920615913610)
    (Row.mk 47783 40960 17921 15360 57891127807 10000000000 6299646991160555487425173647)
    (Row.mk 17921 15360 143387 122880 57891127807 10000000000 50400793507631693656583925450)
    (Row.mk 143387 122880 23901 20480 57891127807 10000000000 8400735178342358931546747310) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
end
