/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27587 20480 165541 122880 30655934119 5000000000 54608890354353889570954217227)
    (Row.mk 165541 122880 4139 3072 30655934119 5000000000 1365312286070715584478943247)
    (Row.mk 4139 3072 55193 40960 30655934119 5000000000 18205364172928693406643633849)
    (Row.mk 55193 40960 82799 61440 30658671657 5000000000 27309846791114367942591162744)
    (Row.mk 82799 61440 165617 122880 30658671657 5000000000 54623294633159065505347172447)
    (Row.mk 165617 122880 13803 10240 30658671657 5000000000 4552241305964961962467573799) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
end
