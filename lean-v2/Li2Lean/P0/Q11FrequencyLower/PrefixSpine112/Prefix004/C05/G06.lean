/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20367 20480 122221 122880 52724023089 10000000000 46360078795915602419620655809)
    (Row.mk 122221 122880 191 192 52724023089 10000000000 72443307001057385641447344)
    (Row.mk 191 192 40753 40960 52724023089 10000000000 15455784714993473205023820533)
    (Row.mk 40753 40960 61139 61440 52740171927 10000000000 23185495894415747652243144217)
    (Row.mk 61139 61440 122297 122880 52740171927 10000000000 46374629412234766812340076745)
    (Row.mk 122297 122880 10193 10240 52740171927 10000000000 3864855584599587127930459728) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
end
