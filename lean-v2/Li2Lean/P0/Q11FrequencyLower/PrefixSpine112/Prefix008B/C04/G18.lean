/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6133 4096 184009 122880 30627621247 5000000000 58103596188579666011252311487)
    (Row.mk 184009 122880 46007 30720 30627621247 5000000000 14526796546332859149225763675)
    (Row.mk 46007 30720 61349 40960 30627621247 5000000000 19370258723897091742546440368)
    (Row.mk 61349 40960 92033 61440 61236594663 10000000000 29057183073830553886451611825)
    (Row.mk 92033 61440 36817 24576 61236594663 10000000000 11623591222648571924143201814)
    (Row.mk 36817 24576 7671 5120 61236594663 10000000000 2421731086184935653242924096) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
end
