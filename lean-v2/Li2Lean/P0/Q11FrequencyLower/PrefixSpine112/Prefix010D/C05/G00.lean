/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 9191 5120 220603 122880 12325259639 2000000000 65000709884045170822523502951)
    (Row.mk 220603 122880 110311 61440 12325259639 2000000000 32502141469733205958378223683)
    (Row.mk 110311 61440 73547 40960 12325259639 2000000000 21669285329154995695886226161)
    (Row.mk 73547 40960 11033 6144 15407725379 2500000000 3250571451402106009559494634)
    (Row.mk 11033 6144 220679 122880 15407725379 2500000000 65015002061199034811729396697)
    (Row.mk 220679 122880 36783 20480 15407725379 2500000000 10836429181156159043692021083) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
end
