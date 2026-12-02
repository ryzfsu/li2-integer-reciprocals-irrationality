/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5049 5120 24239 24576 13107832097 2500000000 9232722661092314256680202654)
    (Row.mk 24239 24576 60607 61440 13107832097 2500000000 23083626051058181540752811380)
    (Row.mk 60607 61440 40411 40960 13107832097 2500000000 15390296959350480331142078263)
    (Row.mk 40411 40960 30313 30720 52447689413 10000000000 11543632408317925864930808225)
    (Row.mk 30313 30720 121271 122880 52447689413 10000000000 46178168367782047349122930381)
    (Row.mk 121271 122880 4043 4096 52447689413 10000000000 1539393569386245598638625733) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
end
