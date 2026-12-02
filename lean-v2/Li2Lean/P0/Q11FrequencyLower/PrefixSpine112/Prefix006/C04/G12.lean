/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12587 10240 151063 122880 29669425091 5000000000 51861028960192812150779211703)
    (Row.mk 151063 122880 75541 61440 29669425091 5000000000 25932320179451406062202250293)
    (Row.mk 75541 61440 50367 40960 29669425091 5000000000 17289417247666241357922307140)
    (Row.mk 50367 40960 1889 1536 59348630523 10000000000 648398288906045004402720172)
    (Row.mk 1889 1536 151139 122880 59348630523 10000000000 51875474467360492450788100096)
    (Row.mk 151139 122880 25193 20480 59348630523 10000000000 8646514301272075166416502362) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
end
