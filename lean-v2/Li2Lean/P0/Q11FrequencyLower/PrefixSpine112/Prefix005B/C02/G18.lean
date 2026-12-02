/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23217 20480 139321 122880 57032996491 10000000000 49626263109816028909431446648)
    (Row.mk 139321 122880 6967 6144 57032996491 10000000000 2481494207997452226213260338)
    (Row.mk 6967 6144 46453 40960 57032996491 10000000000 16544501731134532111742571051)
    (Row.mk 46453 40960 69689 61440 57045527723 10000000000 24818563105091667214630431114)
    (Row.mk 69689 61440 139397 122880 57045527723 10000000000 49640747210291907811486125567)
    (Row.mk 139397 122880 5809 5120 57045527723 10000000000 2068515341405540183567139175) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
end
