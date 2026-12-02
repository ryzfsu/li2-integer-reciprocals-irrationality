/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17973 20480 107857 122880 12069158573 2500000000 43603764736237254704511974203)
    (Row.mk 107857 122880 26969 30720 12069158573 2500000000 10901854846222581864212632965)
    (Row.mk 26969 30720 7193 8192 12069158573 2500000000 2907404933930429960207549377)
    (Row.mk 7193 8192 53957 61440 48295788281 10000000000 21807364304220900605981893033)
    (Row.mk 53957 61440 107933 122880 48295788281 10000000000 43618383183352561439093890494)
    (Row.mk 107933 122880 2249 2560 48295788281 10000000000 908792452785310552669650737) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C05
end
