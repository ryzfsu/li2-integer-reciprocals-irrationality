/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32793 20480 196777 122880 30145634883 5000000000 60513824163375417837610080698)
    (Row.mk 196777 122880 49199 30720 30145634883 5000000000 15129351896981478236264883330)
    (Row.mk 49199 30720 13121 8192 30145634883 5000000000 4034732733551821181387572334)
    (Row.mk 13121 8192 98417 61440 12058421723 2000000000 30262287204715633043856380771)
    (Row.mk 98417 61440 196853 122880 12058421723 2000000000 60528157806389391577476378691)
    (Row.mk 196853 122880 8203 5120 12058421723 2000000000 2522155883089721972117533067) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
end
