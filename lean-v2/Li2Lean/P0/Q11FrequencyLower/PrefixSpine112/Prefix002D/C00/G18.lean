/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3397 4096 101929 122880 23108557287 5000000000 42462281363051532930726114059)
    (Row.mk 101929 122880 25487 30720 23108557287 5000000000 10616485998951184566436589530)
    (Row.mk 25487 30720 33989 40960 23108557287 5000000000 14156535533978181873315161750)
    (Row.mk 33989 40960 50993 61440 11559390653 2500000000 21236634590723921228066939034)
    (Row.mk 50993 61440 20401 24576 11559390653 2500000000 8495386346870302762317766532)
    (Row.mk 20401 24576 4251 5120 11559390653 2500000000 1770024760860518429130971300) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
end
