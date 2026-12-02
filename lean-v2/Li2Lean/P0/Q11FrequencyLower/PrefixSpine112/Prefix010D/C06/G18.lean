/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36897 20480 221401 122880 12338220077 2000000000 65150771834841469748839456741)
    (Row.mk 221401 122880 11071 6144 12338220077 2000000000 3257717228978068639427100945)
    (Row.mk 11071 6144 73813 40960 12338220077 2000000000 21719305772303259631442610057)
    (Row.mk 73813 40960 110729 61440 3084787899 500000000 32580745023443950290468953095)
    (Row.mk 110729 61440 221477 122880 3084787899 500000000 65165062769496950094703604680)
    (Row.mk 221477 122880 9229 5120 3084787899 500000000 2715359811864089142234232132) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
end
