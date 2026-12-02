/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8027 10240 96343 122880 44150609 10000000 41384282548939424605126316610)
    (Row.mk 96343 122880 48181 61440 44150609 10000000 20693976659191056700966189214)
    (Row.mk 48181 61440 32127 40960 44150609 10000000 13797208019688817050399605320)
    (Row.mk 32127 40960 1205 1536 11043083111 2500000000 517441184637501104002395994)
    (Row.mk 1205 1536 96419 122880 11043083111 2500000000 41398965454190672602897711087)
    (Row.mk 96419 122880 16073 20480 11043083111 2500000000 6900439351440974820217803843) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
end
