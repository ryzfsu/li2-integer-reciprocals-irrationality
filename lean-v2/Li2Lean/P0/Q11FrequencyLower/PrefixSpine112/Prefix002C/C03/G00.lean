/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4137 5120 99307 122880 22631338693 5000000000 41956579576646146588811309617)
    (Row.mk 99307 122880 49663 61440 22631338693 5000000000 20980122975294499204743212143)
    (Row.mk 49663 61440 6623 8192 22631338693 5000000000 2797594153128948146134463079)
    (Row.mk 6623 8192 24841 30720 9056743191 2000000000 10491894653922262709629186890)
    (Row.mk 24841 30720 99383 122880 9056743191 2000000000 41971244906860714669413410200)
    (Row.mk 99383 122880 16567 20480 9056743191 2000000000 6995818528409406904103872962) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
end
