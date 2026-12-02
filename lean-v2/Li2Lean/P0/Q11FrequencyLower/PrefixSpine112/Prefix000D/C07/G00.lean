/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3149 5120 15119 24576 35256369511 10000000000 7471358226450202002549643367)
    (Row.mk 15119 24576 37807 61440 35256369511 10000000000 18680249281087409814111523377)
    (Row.mk 37807 61440 25211 40960 35256369511 10000000000 12454735317667077418004749762)
    (Row.mk 25211 40960 18913 30720 17641952519 5000000000 9341978326185471206378104376)
    (Row.mk 18913 30720 75671 122880 17641952519 5000000000 37371620617408409537803937522)
    (Row.mk 75671 122880 2523 4096 17641952519 5000000000 1245844263033747794938120948) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C07
end
