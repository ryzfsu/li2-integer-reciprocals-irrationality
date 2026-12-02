/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12957 20480 77761 122880 18144321317 5000000000 37779189084222686939872315140)
    (Row.mk 77761 122880 3889 6144 18144321317 5000000000 1889144606543656931373604427)
    (Row.mk 3889 6144 25933 40960 18144321317 5000000000 12595531713240951953128992810)
    (Row.mk 25933 40960 38909 61440 2269714207 625000000 18895149055391475365043349713)
    (Row.mk 38909 61440 77837 122880 2269714207 625000000 37794001044064530865711100835)
    (Row.mk 77837 122880 811 1280 2269714207 625000000 393726082703944785691353883) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
end
