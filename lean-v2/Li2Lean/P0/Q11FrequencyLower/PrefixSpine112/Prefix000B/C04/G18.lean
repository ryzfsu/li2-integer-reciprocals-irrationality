/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11209 20480 67273 122880 30980190261 10000000000 35729006148126634881723804179)
    (Row.mk 67273 122880 16823 30720 30980190261 10000000000 8933182973103187885255379872)
    (Row.mk 16823 30720 22437 40960 30980190261 10000000000 11912152530670417916717197531)
    (Row.mk 22437 40960 6733 12288 31011564899 10000000000 3574018324693611675591659688)
    (Row.mk 6733 12288 67349 122880 31011564899 10000000000 35743908857201309810916285762)
    (Row.mk 67349 122880 2807 5120 31011564899 10000000000 1489484767617533174035239502) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
end
