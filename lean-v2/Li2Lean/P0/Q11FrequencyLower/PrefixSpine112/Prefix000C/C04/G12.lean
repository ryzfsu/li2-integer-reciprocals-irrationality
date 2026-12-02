/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5899 10240 70807 122880 32864312461 10000000000 36421240198473697581219140049)
    (Row.mk 70807 122880 35413 61440 32864312461 10000000000 18212478932568863412198641701)
    (Row.mk 35413 61440 4723 8192 32864312461 10000000000 2428578365974252204291016554)
    (Row.mk 4723 8192 4429 7680 8223446853 2500000000 2277024566994673818911198519)
    (Row.mk 4429 7680 70883 122880 8223446853 2500000000 36436110612053630323214328069)
    (Row.mk 70883 122880 11817 20480 8223446853 2500000000 6073304685007205782679636770) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
end
