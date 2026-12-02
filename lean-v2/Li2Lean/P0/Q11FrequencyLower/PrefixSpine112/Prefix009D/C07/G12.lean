/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17261 10240 207151 122880 7585673547 1250000000 62469047976974274705974580110)
    (Row.mk 207151 122880 20717 12288 7585673547 1250000000 6247262661178886964697925082)
    (Row.mk 20717 12288 69063 40960 7585673547 1250000000 20825401746080447315641747855)
    (Row.mk 69063 40960 25901 15360 30344291413 5000000000 7809972982041641058301823176)
    (Row.mk 25901 15360 207227 122880 30344291413 5000000000 62483362466065665733518725802)
    (Row.mk 207227 122880 34541 20480 30344291413 5000000000 10414490177906731657312613062) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
end
