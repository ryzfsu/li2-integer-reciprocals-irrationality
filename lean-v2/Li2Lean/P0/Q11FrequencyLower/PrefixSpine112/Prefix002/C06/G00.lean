/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 389 512 93379 122880 43002360623 10000000000 40811285334731373381284555597)
    (Row.mk 93379 122880 46699 61440 43002360623 10000000000 20407480342993287792535168786)
    (Row.mk 46699 61440 31139 40960 43002360623 10000000000 13606212002418382042888636000)
    (Row.mk 31139 40960 23359 30720 2151239551 500000000 10205577824636296074156204097)
    (Row.mk 23359 30720 18691 24576 2151239551 500000000 8165197311972957278190139242)
    (Row.mk 18691 24576 15579 20480 2151239551 500000000 6804943631870340955416512876) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
end
