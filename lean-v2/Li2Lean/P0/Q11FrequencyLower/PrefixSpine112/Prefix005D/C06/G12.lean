/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12359 10240 148327 122880 7356587857 1250000000 51340833407760475740682621900)
    (Row.mk 148327 122880 74173 61440 7356587857 1250000000 25672223471604843670905950656)
    (Row.mk 74173 61440 9891 8192 7356587857 1250000000 3423204030906407334168113394)
    (Row.mk 9891 8192 4637 3840 58863159959 10000000000 1604739811528841361653241609)
    (Row.mk 4637 3840 148403 122880 58863159959 10000000000 51355287459193306934834387961)
    (Row.mk 148403 122880 24737 20480 58863159959 10000000000 8559816822401739683717261716) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
end
