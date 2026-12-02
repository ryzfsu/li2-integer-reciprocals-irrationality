/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22343 20480 134077 122880 27913508487 5000000000 48626202519489841507110503987)
    (Row.mk 134077 122880 8381 7680 27913508487 5000000000 3039364269771396659121962154)
    (Row.mk 8381 7680 8941 8192 27913508487 5000000000 3242230273031074781906163949)
    (Row.mk 8941 8192 67067 61440 2233627359 400000000 24318539928432565979756770851)
    (Row.mk 67067 61440 134153 122880 2233627359 400000000 48640705600543340941611733066)
    (Row.mk 134153 122880 11181 10240 2233627359 400000000 4053694277208725931388635025) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
end
