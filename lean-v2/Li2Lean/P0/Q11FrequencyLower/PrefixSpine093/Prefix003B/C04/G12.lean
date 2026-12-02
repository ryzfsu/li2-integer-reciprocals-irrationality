/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9243 10240 22187 24576 49293550721 10000000000 8839100284152748115415401503)
    (Row.mk 22187 24576 55477 61440 49293550721 10000000000 22099576082744140641662500027)
    (Row.mk 55477 61440 36991 40960 49293550721 10000000000 14734267628866736936451420736)
    (Row.mk 36991 40960 6937 7680 49312049743 10000000000 2762903349006586199206786870)
    (Row.mk 6937 7680 111011 122880 49312049743 10000000000 44210104258009634479218697039)
    (Row.mk 111011 122880 3701 4096 49312049743 10000000000 1473791830277294092594892985) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
end
