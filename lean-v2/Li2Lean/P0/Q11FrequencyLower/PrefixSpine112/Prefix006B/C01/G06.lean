/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5107 4096 153229 122880 14925065697 2500000000 52272635012063756113198057538)
    (Row.mk 153229 122880 4789 3840 14925065697 2500000000 1633632648881956656192335792)
    (Row.mk 4789 3840 51089 40960 14925065697 2500000000 17426618167369956430611241536)
    (Row.mk 51089 40960 76643 61440 59709486057 10000000000 26141732112864240499908505552)
    (Row.mk 76643 61440 30661 24576 59709486057 10000000000 10457414787016280659942593250)
    (Row.mk 30661 24576 12777 10240 59709486057 10000000000 4357556969180965878454178574) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
end
