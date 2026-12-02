/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25459 20480 152773 122880 477007523 80000000 52185996671070839100535265588)
    (Row.mk 152773 122880 19099 15360 477007523 80000000 6523700845829633718968274273)
    (Row.mk 19099 15360 50937 40960 477007523 80000000 17397738949286835506461522069)
    (Row.mk 50937 40960 15283 12288 29817641333 5000000000 5219682691474412536888456119)
    (Row.mk 15283 12288 152849 122880 29817641333 5000000000 52200436967290901430616208515)
    (Row.mk 152849 122880 12739 10240 29817641333 5000000000 4350337250458650750015191236) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
end
