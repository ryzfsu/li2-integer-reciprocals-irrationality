/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30209 20480 181273 122880 61707434611 10000000000 57586527176985401327781109709)
    (Row.mk 181273 122880 45323 30720 61707434611 10000000000 14397529672632230920467360907)
    (Row.mk 45323 30720 60437 40960 61707434611 10000000000 19197903397799361484951256016)
    (Row.mk 60437 40960 18133 12288 61702029409 10000000000 5759730168559488045903898561)
    (Row.mk 18133 12288 181349 122880 61702029409 10000000000 57600893167121308002781494267)
    (Row.mk 181349 122880 7557 5120 61702029409 10000000000 2400186859915806787110416040) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
end
