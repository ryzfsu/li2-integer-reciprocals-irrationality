/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3541 2560 169987 122880 1927256773 312500000 55451208964079710623994797429)
    (Row.mk 169987 122880 85003 61440 1927256773 312500000 27727403594818209398149113548)
    (Row.mk 85003 61440 11335 8192 1927256773 312500000 3697227026882507568728376827)
    (Row.mk 11335 8192 42511 30720 12335179229 2000000000 13865500901221405436192853277)
    (Row.mk 42511 30720 170063 122880 12335179229 2000000000 55465601794582769743187643366)
    (Row.mk 170063 122880 28347 20480 12335179229 2000000000 9244866662055230536697938891) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
end
