/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11067 10240 132823 122880 277616373 50000000 48386860529253248705594058642)
    (Row.mk 132823 122880 66421 61440 277616373 50000000 24195243752514474415568724688)
    (Row.mk 66421 61440 44287 40960 277616373 50000000 16131371487603851783567674635)
    (Row.mk 44287 40960 1661 1536 55537208141 10000000000 604971767532563918827714062)
    (Row.mk 1661 1536 132899 122880 55537208141 10000000000 48401368324413667307030222687)
    (Row.mk 132899 122880 22153 20480 55537208141 10000000000 8067499204706876588398953332) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
end
