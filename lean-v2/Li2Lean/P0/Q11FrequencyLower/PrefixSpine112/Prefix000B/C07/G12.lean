/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5709 10240 68527 122880 31662398477 10000000000 35974810051293764855268306667)
    (Row.mk 68527 122880 34273 61440 31662398477 10000000000 17989266437951147380885300688)
    (Row.mk 34273 61440 4571 8192 31662398477 10000000000 2398817043782191218333945055)
    (Row.mk 4571 8192 8573 15360 15846513003 5000000000 4498247299224883999777822809)
    (Row.mk 8573 15360 68603 122880 15846513003 5000000000 35989701087114486753424489197)
    (Row.mk 68603 122880 11437 20480 15846513003 5000000000 5998903956115447930759748811) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
end
