/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5177 10240 62143 122880 27938405827 10000000000 34721372538806224908903882903)
    (Row.mk 62143 122880 31081 61440 27938405827 10000000000 17362555440345516580134496563)
    (Row.mk 31081 61440 20727 40960 27938405827 10000000000 11576283057961381474893409988)
    (Row.mk 20727 40960 1555 3072 3497065821 1250000000 868314685460032021712955830)
    (Row.mk 1555 3072 62219 122880 3497065821 1250000000 34736325614258157685555365841)
    (Row.mk 62219 122880 10373 20480 3497065821 1250000000 5790010626911747183487891542) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
end
