/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5633 10240 13523 24576 15583949 5000000 7159212543891442244195505388)
    (Row.mk 13523 24576 33817 61440 15583949 5000000 17899893830749799670920502192)
    (Row.mk 33817 61440 22551 40960 15583949 5000000 11934504186368337675480367311)
    (Row.mk 22551 40960 8459 15360 7799764581 2500000000 4475904676535915016091752151)
    (Row.mk 8459 15360 67691 122880 7799764581 2500000000 35810962221060382567500345893)
    (Row.mk 67691 122880 2257 4096 7799764581 2500000000 1193822899514601877653446271) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
end
