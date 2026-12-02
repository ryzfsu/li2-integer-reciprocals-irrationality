/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8787 10240 105463 122880 5932635399 1250000000 43143080152295825304883935714)
    (Row.mk 105463 122880 52741 61440 5932635399 1250000000 21573368974543908601818419346)
    (Row.mk 52741 61440 35167 40960 5932635399 1250000000 14383465240165622881264790631)
    (Row.mk 35167 40960 1319 1536 2374037693 500000000 539425668331617925739560957)
    (Row.mk 1319 1536 105539 122880 2374037693 500000000 43157711187191965650654584245)
    (Row.mk 105539 122880 17593 20480 2374037693 500000000 7193561480415152231208615388) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
end
