/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28157 20480 168961 122880 98562693 16000000 55256886965335377232704247658)
    (Row.mk 168961 122880 8449 6144 98562693 16000000 2763024291998115764266301473)
    (Row.mk 8449 6144 56333 40960 98562693 16000000 18421361567502390859337238860)
    (Row.mk 56333 40960 84509 61440 1540145293 250000000 27633841776486154677608932810)
    (Row.mk 84509 61440 169037 122880 1540145293 250000000 55271282391360085238754300142)
    (Row.mk 169037 122880 1761 1280 1540145293 250000000 575780012684092283624916291) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
end
