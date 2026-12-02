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

theorem g06 : chainSix packedCoefficients
    (Row.mk 22799 20480 136813 122880 28234628609 5000000000 49148136643098494081984687180)
    (Row.mk 136813 122880 1069 960 28234628609 5000000000 383998124431709455374783729)
    (Row.mk 1069 960 45617 40960 28234628609 5000000000 16385127731416397666058683604)
    (Row.mk 45617 40960 13687 12288 56482336427 10000000000 4915900644407343874497697534)
    (Row.mk 13687 12288 136889 122880 56482336427 10000000000 49162629676735342923565173483)
    (Row.mk 136889 122880 11409 10240 56482336427 10000000000 4097187741019891649364332692) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C05
end
