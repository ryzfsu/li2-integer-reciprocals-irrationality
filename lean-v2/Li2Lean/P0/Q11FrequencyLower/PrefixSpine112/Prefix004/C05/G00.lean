/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5087 5120 122107 122880 3293230629 625000000 46338252257472988469007135625)
    (Row.mk 122107 122880 61063 61440 3293230629 625000000 23170945032539946230824951117)
    (Row.mk 61063 61440 8143 8192 3293230629 625000000 3089701856813363047645097566)
    (Row.mk 8143 8192 30541 30720 52707862479 10000000000 11587291404709867984602158822)
    (Row.mk 30541 30720 122183 122880 52707862479 10000000000 46352803365001793301755390685)
    (Row.mk 122183 122880 20367 20480 52707862479 10000000000 7726073515115371738806494306) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
end
