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

theorem g18 : chainSix packedCoefficients
    (Row.mk 19949 20480 119713 122880 13000450889 2500000000 45879722923860711426307058142)
    (Row.mk 119713 122880 29933 30720 13000450889 2500000000 11470840837968874791298582779)
    (Row.mk 29933 30720 39917 40960 13000450889 2500000000 15295667919594532872202681782)
    (Row.mk 39917 40960 11977 12288 6502308893 1250000000 4589064414459003282622217724)
    (Row.mk 11977 12288 119789 122880 6502308893 1250000000 45894284509299823216864844646)
    (Row.mk 119789 122880 39 40 6502308893 1250000000 14940730746392574736062815) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C07
end
