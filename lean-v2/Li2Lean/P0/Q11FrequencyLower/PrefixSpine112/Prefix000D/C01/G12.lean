/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6089 10240 73087 122880 17011846339 5000000000 36867062559070342089650521293)
    (Row.mk 73087 122880 36553 61440 17011846339 5000000000 18435387626945735065703367067)
    (Row.mk 36553 61440 4875 8192 17011846339 5000000000 2458299193869101630891930751)
    (Row.mk 4875 8192 9143 15360 17026092113 5000000000 4609775065189723760314857898)
    (Row.mk 9143 15360 73163 122880 17026092113 5000000000 36881913094347546904712725116)
    (Row.mk 73163 122880 12197 20480 17026092113 5000000000 6147604271089678294578985322) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
end
