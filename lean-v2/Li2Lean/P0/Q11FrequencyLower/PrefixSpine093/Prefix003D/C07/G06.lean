/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19911 20480 23897 24576 51935015191 10000000000 9167207227906193082135881528)
    (Row.mk 23897 24576 7469 7680 51935015191 10000000000 2864979801326150111822917225)
    (Row.mk 7469 7680 39841 40960 51935015191 10000000000 15281105827246248835664692400)
    (Row.mk 39841 40960 59771 61440 5195172997 1000000000 22923479060548521068053670733)
    (Row.mk 59771 61440 119561 122880 5195172997 1000000000 45850598739298329617580277834)
    (Row.mk 119561 122880 1993 2048 5195172997 1000000000 764237322272460804371424340) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C07
end
