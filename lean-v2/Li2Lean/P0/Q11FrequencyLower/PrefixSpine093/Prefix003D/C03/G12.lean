/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9813 10240 23555 24576 51428081899 10000000000 9101657494075266590733828731)
    (Row.mk 23555 24576 58897 61440 51428081899 10000000000 22755965038979066330105409165)
    (Row.mk 58897 61440 39271 40960 51428081899 10000000000 15171857554637415197652873313)
    (Row.mk 39271 40960 14729 15360 51445150973 10000000000 5689901903530482986450709392)
    (Row.mk 14729 15360 117851 122880 51445150973 10000000000 45522857770958178003209002922)
    (Row.mk 117851 122880 3929 4096 51445150973 10000000000 1517550009735345889429710011) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
end
