/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6469 10240 77647 122880 36235016143 10000000000 37756970009881712364801549303)
    (Row.mk 77647 122880 38833 61440 36235016143 10000000000 18880336641785087643494449432)
    (Row.mk 38833 61440 5179 8192 36235016143 10000000000 2517625101292742481518241401)
    (Row.mk 5179 8192 9713 15360 18130919461 5000000000 4721009964669467140622745259)
    (Row.mk 9713 15360 77723 122880 18130919461 5000000000 37771782877475109464280927675)
    (Row.mk 77723 122880 12957 20480 18130919461 5000000000 6295914333293397371914469946) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
end
