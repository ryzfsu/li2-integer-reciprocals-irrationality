/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18021 10240 216271 122880 15322263533 2500000000 64185856990583289509808896536)
    (Row.mk 216271 122880 21629 12288 15322263533 2500000000 6418943177087482900310673233)
    (Row.mk 21629 12288 72103 40960 15322263533 2500000000 21397668847819139451494156813)
    (Row.mk 72103 40960 27041 15360 30646658163 5000000000 8024572663541543172192678415)
    (Row.mk 27041 15360 216347 122880 30646658163 5000000000 64200156065500897596282654681)
    (Row.mk 216347 122880 36061 20480 30646658163 5000000000 10700621802494060374196851517) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
end
