/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3587 4096 107629 122880 1506246753 312500000 43559907032365567177940846551)
    (Row.mk 107629 122880 841 960 1506246753 312500000 340340327941757126082694898)
    (Row.mk 841 960 35889 40960 1506246753 312500000 14522405632020991040618469844)
    (Row.mk 35889 40960 53843 61440 48219098987 10000000000 21785435895462978112005904192)
    (Row.mk 53843 61440 21541 24576 48219098987 10000000000 8714905332228013083452887465)
    (Row.mk 21541 24576 8977 10240 48219098987 10000000000 3631515125559291879225010273) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C05
end
