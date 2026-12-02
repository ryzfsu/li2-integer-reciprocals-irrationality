/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21317 20480 127921 122880 10856019237 2000000000 47450487660686682723993696780)
    (Row.mk 127921 122880 6397 6144 10856019237 2000000000 2372705970874877450974646785)
    (Row.mk 6397 6144 42653 40960 10856019237 2000000000 15819250385076347780993121929)
    (Row.mk 42653 40960 63989 61440 54295058877 10000000000 23730691436942772773147997889)
    (Row.mk 63989 61440 127997 122880 54295058877 10000000000 47465014573471434117812289373)
    (Row.mk 127997 122880 2667 2560 54295058877 10000000000 988930130291480962145069567) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
end
