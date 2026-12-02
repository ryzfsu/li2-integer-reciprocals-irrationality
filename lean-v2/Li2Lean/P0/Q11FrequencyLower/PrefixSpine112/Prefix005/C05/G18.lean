/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22837 20480 137041 122880 2260859997 400000000 49191614920641352388563748096)
    (Row.mk 137041 122880 6853 6144 2260859997 400000000 2459761899950639390704525427)
    (Row.mk 6853 6144 45693 40960 2260859997 400000000 16399620353419924390933507292)
    (Row.mk 45693 40960 68549 61440 11306905943 2000000000 24601242052193045689634336902)
    (Row.mk 68549 61440 137117 122880 11306905943 2000000000 49206107131395524216052906472)
    (Row.mk 137117 122880 2857 2560 11306905943 2000000000 1025202711276913590294251988) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C05
end
