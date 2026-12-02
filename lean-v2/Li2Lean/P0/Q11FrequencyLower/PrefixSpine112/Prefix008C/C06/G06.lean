/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31387 20480 188341 122880 30236886931 5000000000 58921850227949649881714254400)
    (Row.mk 188341 122880 4709 3072 30236886931 5000000000 1473135947606411632351269870)
    (Row.mk 4709 3072 62793 40960 30236886931 5000000000 19643008523532759688034785401)
    (Row.mk 62793 40960 94199 61440 1889670051 312500000 29466306613488455561549814800)
    (Row.mk 94199 61440 188417 122880 1889670051 312500000 58936200873394180954065081739)
    (Row.mk 188417 122880 15703 10240 1889670051 312500000 4911649042487658965997703220) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
end
