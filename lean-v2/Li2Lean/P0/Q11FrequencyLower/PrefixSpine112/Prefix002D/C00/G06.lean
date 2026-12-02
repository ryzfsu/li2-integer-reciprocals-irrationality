/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16947 20480 101701 122880 369081563 80000000 42418327690877674327720103805)
    (Row.mk 101701 122880 2543 3072 369081563 80000000 1060549766091244047865184479)
    (Row.mk 2543 3072 33913 40960 369081563 80000000 14141884523238537459415166150)
    (Row.mk 33913 40960 50879 61440 46155694247 10000000000 21214658234541071186491231731)
    (Row.mk 50879 61440 101777 122880 46155694247 10000000000 42432979341756266114521442379)
    (Row.mk 101777 122880 8483 10240 46155694247 10000000000 3536386848978741281751393164) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
end
