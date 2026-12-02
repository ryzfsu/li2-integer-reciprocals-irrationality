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

theorem g00 : chainSix packedCoefficients
    (Row.mk 4479 5120 21503 24576 12040363397 2500000000 8707595369810944926990268335)
    (Row.mk 21503 24576 53767 61440 12040363397 2500000000 21770815970666110272412451586)
    (Row.mk 53767 61440 35851 40960 12040363397 2500000000 14515095669637050414274916887)
    (Row.mk 35851 40960 26893 30720 24090340483 5000000000 10887235512949433897243966032)
    (Row.mk 26893 30720 107591 122880 24090340483 5000000000 43552597069998190313688695668)
    (Row.mk 107591 122880 3587 4096 24090340483 5000000000 1451875068783957667289598200) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C05
end
