/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22039 20480 132253 122880 55383275323 10000000000 48278042869078748160529058963)
    (Row.mk 132253 122880 8267 7680 55383275323 10000000000 3017604399158401694442570356)
    (Row.mk 8267 7680 44097 40960 55383275323 10000000000 16095099295291693225300571883)
    (Row.mk 44097 40960 13231 12288 55397329507 10000000000 4828892536710478829702721208)
    (Row.mk 13231 12288 132329 122880 55397329507 10000000000 48292552830227634169508890490)
    (Row.mk 132329 122880 11029 10240 55397329507 10000000000 4024681689603974770158043392) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
end
