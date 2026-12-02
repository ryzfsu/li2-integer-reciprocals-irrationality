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

theorem g12 : chainSix packedCoefficients
    (Row.mk 8977 10240 107743 122880 24119144827 5000000000 43581836327646467351207547539)
    (Row.mk 107743 122880 53881 61440 24119144827 5000000000 21792745561975578712201037330)
    (Row.mk 53881 61440 35927 40960 24119144827 5000000000 14529715298543922751850029726)
    (Row.mk 35927 40960 2695 3072 48257468081 10000000000 1089820016067362330262321015)
    (Row.mk 2695 3072 107819 122880 48257468081 10000000000 43596455365145523536569797121)
    (Row.mk 107819 122880 17973 20480 48257468081 10000000000 7266685010498508060590251291) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C05
end
