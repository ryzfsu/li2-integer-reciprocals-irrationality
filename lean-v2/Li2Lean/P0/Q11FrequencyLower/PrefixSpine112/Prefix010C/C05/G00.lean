/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 9039 5120 43391 24576 61340530149 10000000000 12862908846723616532994706769)
    (Row.mk 43391 24576 108487 61440 61340530149 10000000000 32159059368598338330640576107)
    (Row.mk 108487 61440 72331 40960 61340530149 10000000000 21440564411037499979514802681)
    (Row.mk 72331 40960 54253 30720 61344851863 10000000000 16081316930341707484027279027)
    (Row.mk 54253 30720 217031 122880 61344851863 10000000000 64328842201960943806655232915)
    (Row.mk 217031 122880 7235 4096 61344851863 10000000000 2144413889163203947209267243) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
end
