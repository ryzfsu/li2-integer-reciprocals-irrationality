/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1119 2048 67159 122880 3091733093 1000000000 35706650743186661549751203973)
    (Row.mk 67159 122880 33589 61440 3091733093 1000000000 17855188377946140592198428880)
    (Row.mk 33589 61440 22399 40960 3091733093 1000000000 11904700907942102941607399035)
    (Row.mk 22399 40960 4201 7680 30948779027 10000000000 2232364290437672234527064397)
    (Row.mk 4201 7680 13447 24576 30948779027 10000000000 7144310905087125446919300688)
    (Row.mk 13447 24576 11209 20480 30948779027 10000000000 5954213393189820421325444509) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
end
