/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3009 2560 144451 122880 1815929141 312500000 50603352579039515025950157778)
    (Row.mk 144451 122880 14447 12288 1815929141 312500000 5060696925511662858909647009)
    (Row.mk 14447 12288 48163 40960 1815929141 312500000 16870195305154265339746088798)
    (Row.mk 48163 40960 36127 30720 14530276681 2500000000 12653550640020347375406125811)
    (Row.mk 36127 30720 144527 122880 14530276681 2500000000 50617819188975780243070866887)
    (Row.mk 144527 122880 24091 20480 14530276681 2500000000 8436905967024889745386627765) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
end
