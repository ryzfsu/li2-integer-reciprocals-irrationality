/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17641 10240 211711 122880 60965990357 10000000000 63327683731841013909775273555)
    (Row.mk 211711 122880 21173 12288 60965990357 10000000000 6333126040021161738961368175)
    (Row.mk 21173 12288 70583 40960 60965990357 10000000000 21111612353518541425332487087)
    (Row.mk 70583 40960 26471 15360 1905305949 312500000 7917301714109299291486393953)
    (Row.mk 26471 15360 211787 122880 1905305949 312500000 63341990357169287010088544136)
    (Row.mk 211787 122880 35301 20480 1905305949 312500000 10557594498906943575550328185) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
end
