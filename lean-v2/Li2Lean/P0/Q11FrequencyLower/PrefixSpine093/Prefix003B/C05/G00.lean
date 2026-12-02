/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4631 5120 111163 122880 12341868633 2500000000 44239308800311923691770949684)
    (Row.mk 111163 122880 55591 61440 12341868633 2500000000 22121479631035399674860607261)
    (Row.mk 55591 61440 37067 40960 12341868633 2500000000 14748869900095711457100905523)
    (Row.mk 37067 40960 5561 6144 24692962693 5000000000 2212513005748337760147354666)
    (Row.mk 5561 6144 111239 122880 24692962693 5000000000 44253910506115486331078688174)
    (Row.mk 111239 122880 18543 20480 24692962693 5000000000 7376260145623191713825640027) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
end
