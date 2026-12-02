/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1099 640 211027 122880 60920910269 10000000000 63198918313289426279674205839)
    (Row.mk 211027 122880 105523 61440 60920910269 10000000000 31601247635762866611602194448)
    (Row.mk 105523 61440 14071 8192 60920910269 10000000000 4213738148112418985136121035)
    (Row.mk 14071 8192 52771 30720 60924629771 10000000000 15802412290943112982506737574)
    (Row.mk 52771 30720 211103 122880 60924629771 10000000000 63213226097785605357594327547)
    (Row.mk 211103 122880 35187 20480 60924629771 10000000000 10536133837287852570310494652) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
end
