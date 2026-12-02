/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34617 20480 207721 122880 30358859787 5000000000 62576403389713328942245618995)
    (Row.mk 207721 122880 10387 6144 30358859787 5000000000 3128999088714396579825354783)
    (Row.mk 10387 6144 69253 40960 30358859787 5000000000 20861186716847791056808361037)
    (Row.mk 69253 40960 103889 61440 60720999403 10000000000 31293569259240540295400892741)
    (Row.mk 103889 61440 207797 122880 60720999403 10000000000 62590716878102480454808187707)
    (Row.mk 207797 122880 8659 5120 60720999403 10000000000 2608095634558708292920007175) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
end
