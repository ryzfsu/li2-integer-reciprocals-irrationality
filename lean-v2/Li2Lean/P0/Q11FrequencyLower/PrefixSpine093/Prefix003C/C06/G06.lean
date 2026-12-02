/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19227 20480 115381 122880 633756141 125000000 45049144080637820854968350167)
    (Row.mk 115381 122880 2885 3072 633756141 125000000 1126319736385902955648351190)
    (Row.mk 2885 3072 38473 40960 633756141 125000000 15018811602646244299735000546)
    (Row.mk 38473 40960 57719 61440 50718057929 10000000000 22530040069075538012562810543)
    (Row.mk 57719 61440 115457 122880 50718057929 10000000000 45063725446078556970065989174)
    (Row.mk 115457 122880 9623 10240 50718057929 10000000000 3755614227643881943097509146) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
end
