/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6057 4096 181729 122880 61661134101 10000000000 57672720559942341415684891390)
    (Row.mk 181729 122880 45437 30720 61661134101 10000000000 14419077954462821933412859914)
    (Row.mk 45437 30720 60589 40960 61661134101 10000000000 19226634355044552400279583933)
    (Row.mk 60589 40960 90893 61440 61654828049 10000000000 28841747150895717289521056584)
    (Row.mk 90893 61440 36361 24576 61654828049 10000000000 11537417105565320825990065718)
    (Row.mk 36361 24576 947 640 61654828049 10000000000 300472274704380987579713719) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
end
