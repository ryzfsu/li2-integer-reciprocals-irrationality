/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18467 20480 110821 122880 49256516543 10000000000 44173596456223811307657702370)
    (Row.mk 110821 122880 2771 3072 49256516543 10000000000 1104431183568674505077455854)
    (Row.mk 2771 3072 36953 40960 49256516543 10000000000 14726966068540798768576876053)
    (Row.mk 36953 40960 55439 61440 12318759913 2500000000 22092274522427960743069006635)
    (Row.mk 55439 61440 110897 122880 12318759913 2500000000 44188199860453415639713695666)
    (Row.mk 110897 122880 9243 10240 12318759913 2500000000 3682654221035061390625699171) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
end
