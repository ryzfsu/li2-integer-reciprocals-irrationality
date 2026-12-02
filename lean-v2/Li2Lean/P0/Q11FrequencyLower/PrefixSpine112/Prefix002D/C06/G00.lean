/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2173 2560 104323 122880 47065061759 10000000000 42923565648550976768692253378)
    (Row.mk 104323 122880 52171 61440 47065061759 10000000000 21463612490108024328230134635)
    (Row.mk 52171 61440 34787 40960 47065061759 10000000000 14310294762035596770138208345)
    (Row.mk 34787 40960 5219 6144 47084981111 10000000000 2146727178311489597979223643)
    (Row.mk 5219 6144 104399 122880 47084981111 10000000000 42938202820591641540070084565)
    (Row.mk 104399 122880 17403 20480 47084981111 10000000000 7156977008199820782676555834) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
end
