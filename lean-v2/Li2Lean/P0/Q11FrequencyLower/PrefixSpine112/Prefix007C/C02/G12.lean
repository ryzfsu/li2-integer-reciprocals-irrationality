/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2867 2048 172039 122880 12357571271 2000000000 55839748717046795574959359914)
    (Row.mk 172039 122880 86029 61440 12357571271 2000000000 27921672832364604520008665392)
    (Row.mk 86029 61440 57359 40960 12357571271 2000000000 18615647533567974560985582378)
    (Row.mk 57359 40960 2689 1920 123581107 20000000 872664680077706273946615275)
    (Row.mk 2689 1920 34423 24576 123581107 20000000 11170827287507860805531469216)
    (Row.mk 34423 24576 28689 20480 123581107 20000000 9309622223067415336181308037) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
end
