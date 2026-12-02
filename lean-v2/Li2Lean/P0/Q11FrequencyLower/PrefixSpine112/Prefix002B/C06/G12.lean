/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8103 10240 19451 24576 1779863393 400000000 8312089434910709900859644132)
    (Row.mk 19451 24576 48637 61440 1779863393 400000000 20782058286088698382738568030)
    (Row.mk 48637 61440 32431 40960 1779863393 400000000 13855928647135669730106083247)
    (Row.mk 32431 40960 3041 3840 11129523847 2500000000 1299107977570309548839667972)
    (Row.mk 3041 3840 97331 122880 11129523847 2500000000 41575124594713601954648404205)
    (Row.mk 97331 122880 3245 4096 11129523847 2500000000 1385959795960187057529717412) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
end
