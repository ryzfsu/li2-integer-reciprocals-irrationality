/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19113 20480 114697 122880 50488764753 10000000000 44917895693178746778156693892)
    (Row.mk 114697 122880 28679 30720 50488764753 10000000000 11230385468560139699968786630)
    (Row.mk 28679 30720 7649 8192 50488764753 10000000000 2995012535520712816050168612)
    (Row.mk 7649 8192 57377 61440 50506474027 10000000000 22464417084447311487894844741)
    (Row.mk 57377 61440 114773 122880 50506474027 10000000000 44932480282497825068819352369)
    (Row.mk 114773 122880 4783 5120 50506474027 10000000000 1872338598901073782219512668) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
end
