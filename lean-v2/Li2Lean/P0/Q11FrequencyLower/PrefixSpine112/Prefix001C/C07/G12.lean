/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7229 10240 86767 122880 40303419363 10000000000 39530382831024960336946832852)
    (Row.mk 86767 122880 43393 61440 40303419363 10000000000 19767034565751917172326618918)
    (Row.mk 43393 61440 5787 8192 40303419363 10000000000 2635850359932396643968657922)
    (Row.mk 5787 8192 10853 15360 40327534453 10000000000 4942680204185066836448257124)
    (Row.mk 10853 15360 86843 122880 40327534453 10000000000 39545127834996814327325679137)
    (Row.mk 86843 122880 14477 20480 40327534453 10000000000 6591469000590668321911028662) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
end
