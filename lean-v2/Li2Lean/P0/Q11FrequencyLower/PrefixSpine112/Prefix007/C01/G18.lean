/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27397 20480 164401 122880 305990281 50000000 54392802045222830943702112599)
    (Row.mk 164401 122880 8221 6144 305990281 50000000 2719820194464501643335894489)
    (Row.mk 8221 6144 54813 40960 305990281 50000000 18133335240230063765405377169)
    (Row.mk 54813 40960 82229 61440 15300984753 2500000000 27201803769712911062686861423)
    (Row.mk 82229 61440 164477 122880 15300984753 2500000000 54407209345499440572302613981)
    (Row.mk 164477 122880 3427 2560 15300984753 2500000000 1133558565394032524589148114) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
end
