/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13793 20480 82777 122880 38576393959 10000000000 38755513939069217369761072616)
    (Row.mk 82777 122880 20699 30720 38576393959 10000000000 9689801844746595909369277710)
    (Row.mk 20699 30720 5521 8192 38576393959 10000000000 2584193385592532149400674689)
    (Row.mk 5521 8192 41417 61440 38601621579 10000000000 19383297076892010640912369446)
    (Row.mk 41417 61440 82853 122880 38601621579 10000000000 38770287488684504952945382139)
    (Row.mk 82853 122880 3453 5120 38601621579 10000000000 1615582532858309730871167458) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
end
