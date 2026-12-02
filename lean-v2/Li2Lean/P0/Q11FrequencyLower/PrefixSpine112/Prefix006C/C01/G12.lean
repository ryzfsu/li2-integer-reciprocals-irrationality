/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13081 10240 156991 122880 60276174249 10000000000 52987091316288809809556891946)
    (Row.mk 156991 122880 15701 12288 60276174249 10000000000 5299069829928467803346356140)
    (Row.mk 15701 12288 52343 40960 60276174249 10000000000 17664768422859484499117517369)
    (Row.mk 52343 40960 19631 15360 60284374301 10000000000 6624739028021616730163319993)
    (Row.mk 19631 15360 157067 122880 60284374301 10000000000 53001519166070915933223944334)
    (Row.mk 157067 122880 26181 20480 60284374301 10000000000 8834187682379199311514781428) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
end
