/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8901 10240 106831 122880 4792976901 1000000000 43406377025182361301772560514)
    (Row.mk 106831 122880 10685 12288 4792976901 1000000000 4341003301076800776352555874)
    (Row.mk 10685 12288 35623 40960 4792976901 1000000000 14471229657143261284395613173)
    (Row.mk 35623 40960 13361 15360 47949143569 10000000000 5427168113396748214958433779)
    (Row.mk 13361 15360 106907 122880 47949143569 10000000000 43421000818006907348496008136)
    (Row.mk 106907 122880 17821 20480 47949143569 10000000000 7237442783989140093794215112) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
end
