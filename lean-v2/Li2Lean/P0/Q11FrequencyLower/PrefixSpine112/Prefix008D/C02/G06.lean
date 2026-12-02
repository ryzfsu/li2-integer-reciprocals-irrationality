/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31691 20480 38033 24576 60364560843 10000000000 11853244394309560278785832949)
    (Row.mk 38033 24576 23773 15360 60364560843 10000000000 7408726087431220927277124715)
    (Row.mk 23773 15360 63401 40960 60364560843 10000000000 19757798472519807059661959896)
    (Row.mk 63401 40960 95111 61440 12072401053 2000000000 29638491062939270104612200637)
    (Row.mk 95111 61440 190241 122880 12072401053 2000000000 59280568824408901606878634743)
    (Row.mk 190241 122880 3171 2048 12072401053 2000000000 988069258552538033916444492) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
end
