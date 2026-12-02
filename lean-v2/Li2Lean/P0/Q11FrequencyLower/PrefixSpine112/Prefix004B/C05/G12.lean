/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10497 10240 125983 122880 13441077403 2500000000 47079947437875980494025142511)
    (Row.mk 125983 122880 63001 61440 13441077403 2500000000 23541790582020523810360779521)
    (Row.mk 63001 61440 42007 40960 13441077403 2500000000 15695738290224245372785728060)
    (Row.mk 42007 40960 3151 3072 26889837599 5000000000 1177271213944389194834362826)
    (Row.mk 3151 3072 126059 122880 26889837599 5000000000 47094482225354063032354918532)
    (Row.mk 126059 122880 21013 20480 26889837599 5000000000 7849685978902123467097519012) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
end
