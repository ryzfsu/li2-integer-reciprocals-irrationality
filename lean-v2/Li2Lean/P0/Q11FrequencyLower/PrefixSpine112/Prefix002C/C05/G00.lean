/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 835 1024 100219 122880 45597740633 10000000000 42132534520378541386263636643)
    (Row.mk 100219 122880 50119 61440 45597740633 10000000000 21068099788874767817167499112)
    (Row.mk 50119 61440 33419 40960 45597740633 10000000000 14046621535955729733386048801)
    (Row.mk 33419 40960 25069 30720 22809286157 5000000000 10535882402684653094774314978)
    (Row.mk 25069 30720 20059 24576 22809286157 5000000000 8429438917274182588100186329)
    (Row.mk 20059 24576 16719 20480 22809286157 5000000000 7025143255795199354807714687) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C05
end
