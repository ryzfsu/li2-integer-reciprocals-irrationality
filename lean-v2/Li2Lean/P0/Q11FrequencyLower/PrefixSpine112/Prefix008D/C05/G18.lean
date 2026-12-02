/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31957 20480 191761 122880 12061760479 2000000000 59567473147847568096629860015)
    (Row.mk 191761 122880 9589 6144 12061760479 2000000000 2978552952967529471518837059)
    (Row.mk 9589 6144 63933 40960 12061760479 2000000000 19858214987069702478620955465)
    (Row.mk 63933 40960 95909 61440 60307365887 10000000000 29789115426712431783366160706)
    (Row.mk 95909 61440 191837 122880 60307365887 10000000000 59581816735999598852713913742)
    (Row.mk 191837 122880 3997 2560 60307365887 10000000000 1241362554352813622911490572) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
end
