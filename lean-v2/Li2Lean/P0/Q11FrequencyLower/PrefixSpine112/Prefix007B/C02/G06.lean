/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28043 20480 168277 122880 12310053591 2000000000 55127319412137448519887896892)
    (Row.mk 168277 122880 21037 15360 12310053591 2000000000 6891364840412060817234376780)
    (Row.mk 21037 15360 11221 8192 12310053591 2000000000 3675634534819203903490627085)
    (Row.mk 11221 8192 84167 61440 1231093661 200000000 27569058654557273681112166224)
    (Row.mk 84167 61440 168353 122880 1231093661 200000000 55141716583778335136167152925)
    (Row.mk 168353 122880 14031 10240 1231093661 200000000 4595442987190150284409186805) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
end
