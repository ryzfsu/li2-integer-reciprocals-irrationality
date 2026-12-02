/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13841 10240 166111 122880 61365674719 10000000000 54716917573614042278033744223)
    (Row.mk 166111 122880 16613 12288 61365674719 10000000000 5472051828764475707876725932)
    (Row.mk 16613 12288 55383 40960 61365674719 10000000000 18241372996410727278026691543)
    (Row.mk 55383 40960 20771 15360 12274187813 2000000000 6840964959797346573576712195)
    (Row.mk 20771 15360 166187 122880 12274187813 2000000000 54731320355086984732207283383)
    (Row.mk 166187 122880 27701 20480 12274187813 2000000000 9122486836559878833353098925) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
end
