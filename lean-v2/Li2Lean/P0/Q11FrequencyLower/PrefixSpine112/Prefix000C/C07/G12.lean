/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6013 10240 14435 24576 4195580301 1250000000 7337761026106155375049290314)
    (Row.mk 14435 24576 36097 61440 4195580301 1250000000 18346259896175432854392334878)
    (Row.mk 36097 61440 24071 40960 4195580301 1250000000 12232078137633057477609294567)
    (Row.mk 24071 40960 9029 15360 16796755829 5000000000 4587493624023528642055874151)
    (Row.mk 9029 15360 72251 122880 16796755829 5000000000 36703663530230562696324077268)
    (Row.mk 72251 122880 2409 4096 16796755829 5000000000 1223579267567956492651016559) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
end
