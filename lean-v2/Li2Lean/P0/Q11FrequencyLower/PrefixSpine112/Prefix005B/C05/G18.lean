/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4689 4096 140689 122880 28665132271 5000000000 49886936305823552352067395364)
    (Row.mk 140689 122880 35177 30720 28665132271 5000000000 12472639041093173113642284288)
    (Row.mk 35177 30720 46909 40960 28665132271 5000000000 16631392002167811316961275589)
    (Row.mk 46909 40960 70373 61440 11468498489 2000000000 24948897916109675032820046292)
    (Row.mk 70373 61440 28153 24576 11468498489 2000000000 9980283128304802594093041162)
    (Row.mk 28153 24576 2933 2560 11468498489 2000000000 1039688238217104037174556714) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
end
