/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3453 5120 82891 122880 2414177039 625000000 38777674053538803427710752993)
    (Row.mk 82891 122880 8291 12288 2414177039 625000000 3878136728351260709276321032)
    (Row.mk 8291 12288 27643 40960 2414177039 625000000 12928353492843611038278245249)
    (Row.mk 27643 40960 20737 30720 19326013569 5000000000 9697188409650866543500349225)
    (Row.mk 20737 30720 82967 122880 19326013569 5000000000 38792446763740487053591798087)
    (Row.mk 82967 122880 13831 20480 19326013569 5000000000 6466023308991978773688617387) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
end
