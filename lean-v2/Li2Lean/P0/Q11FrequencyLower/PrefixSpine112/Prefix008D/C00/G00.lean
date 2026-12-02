/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 197 128 189139 122880 6041893809 1000000000 59072524073812245428993313256)
    (Row.mk 189139 122880 94579 61440 6041893809 1000000000 29538055666575411462495661676)
    (Row.mk 94579 61440 63059 40960 6041893809 1000000000 19693232860866817196197972300)
    (Row.mk 63059 40960 47299 30720 30207735527 5000000000 14770821455540733161569515911)
    (Row.mk 47299 30720 37843 24576 30207735527 5000000000 11817374610368013376427553300)
    (Row.mk 37843 24576 31539 20480 30207735527 5000000000 9848410045272275773003559069) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
end
