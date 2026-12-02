/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20557 20480 123361 122880 53044722631 10000000000 46578303835933940206692964194)
    (Row.mk 123361 122880 6169 6144 53044722631 10000000000 2329097015085923373313947857)
    (Row.mk 6169 6144 41133 40960 53044722631 10000000000 15528525582443910321912138556)
    (Row.mk 41133 40960 61709 61440 53060631353 10000000000 23294606586389227005540496254)
    (Row.mk 61709 61440 123437 122880 53060631353 10000000000 46592849578063358407581767172)
    (Row.mk 123437 122880 643 640 53060631353 10000000000 242690031058287314897746229) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
end
