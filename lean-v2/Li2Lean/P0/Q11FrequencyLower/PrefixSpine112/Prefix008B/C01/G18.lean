/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30437 20480 182641 122880 30771788109 5000000000 57845088987024478328153586489)
    (Row.mk 182641 122880 9133 6144 30771788109 5000000000 2892433986854396408296271451)
    (Row.mk 9133 6144 60893 40960 30771788109 5000000000 19284090158873169447502375608)
    (Row.mk 60893 40960 91349 61440 15383716053 2500000000 28927930602810589896613613827)
    (Row.mk 91349 61440 182717 122880 15383716053 2500000000 57859451924094902960885803709)
    (Row.mk 182717 122880 3807 2560 15383716053 2500000000 1205480054834221620748142495) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
end
