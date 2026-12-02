/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32033 20480 192217 122880 60298271917 10000000000 59653532365557364693387982924)
    (Row.mk 192217 122880 48059 30720 60298271917 10000000000 14914279511518022683355374468)
    (Row.mk 48059 30720 12817 8192 60298271917 10000000000 3977380247798932773026577745)
    (Row.mk 12817 8192 96137 61440 60297106759 10000000000 29832144689147399297441102311)
    (Row.mk 96137 61440 192293 122880 60297106759 10000000000 59667875030006242626635175802)
    (Row.mk 192293 122880 8013 5120 60297106759 10000000000 2486310861338335590197925093) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
end
