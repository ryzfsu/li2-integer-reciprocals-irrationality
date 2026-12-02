/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10877 10240 130543 122880 858688439 156250000 47951491600693910618487657452)
    (Row.mk 130543 122880 65281 61440 858688439 156250000 23977560382688792725715570526)
    (Row.mk 65281 61440 43527 40960 858688439 156250000 15986249970524548768907887463)
    (Row.mk 43527 40960 3265 3072 54970474507 10000000000 1199059475982157246611714393)
    (Row.mk 3265 3072 130619 122880 54970474507 10000000000 47966008148519711513308470820)
    (Row.mk 130619 122880 21773 20480 54970474507 10000000000 7994939539879684225154976940) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
end
