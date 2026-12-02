/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16577 10240 198943 122880 1885495563 312500000 60922275701097997115943764633)
    (Row.mk 198943 122880 99481 61440 1885495563 312500000 30462929043691511810157890717)
    (Row.mk 99481 61440 66327 40960 1885495563 312500000 20309813488217578644623822675)
    (Row.mk 66327 40960 4975 3072 754217019 125000000 1523325570822718103574857037)
    (Row.mk 4975 3072 199019 122880 754217019 125000000 60936605192152577956152463554)
    (Row.mk 199019 122880 33173 20480 754217019 125000000 10156697923730981117335411756) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
end
