/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9129 10240 109567 122880 48845953389 10000000000 43932585365021861606714718162)
    (Row.mk 109567 122880 54793 61440 48845953389 10000000000 21968118912678518569989838325)
    (Row.mk 54793 61440 7307 8192 48845953389 10000000000 2929326017443544428707969578)
    (Row.mk 7307 8192 13703 15360 12216185587 2500000000 5492942834239530450930276827)
    (Row.mk 13703 15360 109643 122880 12216185587 2500000000 43947195062152260767153898640)
    (Row.mk 109643 122880 18277 20480 12216185587 2500000000 7325141237727867995872706838) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
end
