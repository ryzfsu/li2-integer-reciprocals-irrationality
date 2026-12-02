/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15807 20480 94861 122880 43581080843 10000000000 41097873294718445888758656466)
    (Row.mk 94861 122880 593 768 43581080843 10000000000 256884664569460077196110728)
    (Row.mk 593 768 31633 40960 43581080843 10000000000 13701739779381680085933053002)
    (Row.mk 31633 40960 47459 61440 43603154739 10000000000 20554446157910300201395493906)
    (Row.mk 47459 61440 94937 122880 43603154739 10000000000 41112565264148160705533750725)
    (Row.mk 94937 122880 7913 10240 43603154739 10000000000 3426353181927965517580092492) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
end
