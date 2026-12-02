/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20633 20480 123817 122880 26585831111 5000000000 46665573457037846802498227016)
    (Row.mk 123817 122880 30959 30720 26585831111 5000000000 11667302360003161298819563130)
    (Row.mk 30959 30720 8257 8192 26585831111 5000000000 3111523026861941745979623278)
    (Row.mk 8257 8192 61937 61440 53187476597 10000000000 23338240672895988620253451290)
    (Row.mk 61937 61440 123893 122880 53187476597 10000000000 46680117268605884316192479228)
    (Row.mk 123893 122880 5163 5120 53187476597 10000000000 1945156382140647162480947754) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
end
