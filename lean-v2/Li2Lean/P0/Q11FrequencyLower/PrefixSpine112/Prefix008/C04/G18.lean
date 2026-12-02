/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30057 20480 180361 122880 61780990837 10000000000 57414121934583231705096161150)
    (Row.mk 180361 122880 9019 6144 61780990837 10000000000 2870885698142713947959682001)
    (Row.mk 9019 6144 60133 40960 61780990837 10000000000 19140435326784840610282480043)
    (Row.mk 60133 40960 90209 61440 3861065539 625000000 28712448993542990756107909980)
    (Row.mk 90209 61440 180437 122880 3861065539 625000000 57428489983050678683716489553)
    (Row.mk 180437 122880 7519 5120 3861065539 625000000 2393003415343776396424601223) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
end
