/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5557 10240 66703 122880 30664385277 10000000000 35617212970238987490062455347)
    (Row.mk 66703 122880 33361 61440 30664385277 10000000000 17810470030840947123627460777)
    (Row.mk 33361 61440 22247 40960 30664385277 10000000000 11874889036005041798442425810)
    (Row.mk 22247 40960 1669 3072 15348069267 5000000000 890709852731320938798468612)
    (Row.mk 1669 3072 66779 122880 15348069267 5000000000 35632121065409181240555603855)
    (Row.mk 66779 122880 11133 20480 15348069267 5000000000 5939307996083050148969510743) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C03
end
