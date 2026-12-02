/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 911 1024 109339 122880 48770676311 10000000000 43888753963769507740903651263)
    (Row.mk 109339 122880 54679 61440 48770676311 10000000000 21946203356520760558496731266)
    (Row.mk 54679 61440 36459 40960 48770676311 10000000000 14632019812734133293642438973)
    (Row.mk 36459 40960 27349 30720 48789513769 10000000000 10974928034814540653829373903)
    (Row.mk 27349 30720 21883 24576 48789513769 10000000000 8780672963242965172022594862)
    (Row.mk 21883 24576 18239 20480 48789513769 10000000000 7317836244846400685580352274) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
end
