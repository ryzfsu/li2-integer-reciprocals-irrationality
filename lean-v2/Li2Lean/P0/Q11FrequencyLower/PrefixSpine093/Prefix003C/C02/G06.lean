/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18923 20480 113557 122880 50132078417 10000000000 44699083461515936758854065408)
    (Row.mk 113557 122880 14197 15360 50132078417 10000000000 5587841375271033783788141457)
    (Row.mk 14197 15360 7573 8192 50132078417 10000000000 2980425234666468613500548130)
    (Row.mk 7573 8192 56807 61440 6268753249 1250000000 22355013007503899755144582538)
    (Row.mk 56807 61440 113633 122880 6268753249 1250000000 44713673487206165290849494658)
    (Row.mk 113633 122880 9471 10240 6268753249 1250000000 3726443411383142398712712638) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
end
