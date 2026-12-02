/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4061 5120 97483 122880 44582547661 10000000000 41604478073673008216295820352)
    (Row.mk 97483 122880 48751 61440 44582547661 10000000000 20804073565530840524652358234)
    (Row.mk 48751 61440 32507 40960 44582547661 10000000000 13870605386715388567278266892)
    (Row.mk 32507 40960 4877 6144 8920801063 2000000000 2080774258046697424490137742)
    (Row.mk 4877 6144 97559 122880 8920801063 2000000000 41619154133432513031527674814)
    (Row.mk 97559 122880 16263 20480 8920801063 2000000000 6937137179608223374828481580) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
end
