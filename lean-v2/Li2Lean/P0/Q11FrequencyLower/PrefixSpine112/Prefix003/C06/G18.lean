/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18049 20480 108313 122880 48429524281 10000000000 43691469530399838253584977843)
    (Row.mk 108313 122880 27083 30720 48429524281 10000000000 10923780897666922327594384718)
    (Row.mk 27083 30720 36117 40960 48429524281 10000000000 14566259208832114761833495490)
    (Row.mk 36117 40960 10837 12288 24224290311 5000000000 4370243163789193338920247802)
    (Row.mk 10837 12288 108389 122880 24224290311 5000000000 43706085624860584740704003146)
    (Row.mk 108389 122880 4517 5120 24224290311 5000000000 1821239149475351015379402292) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
end
