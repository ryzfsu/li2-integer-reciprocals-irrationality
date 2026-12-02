/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7139 5120 34271 24576 12350651297 2000000000 11142050156804271995055871070)
    (Row.mk 34271 24576 85687 61440 12350651297 2000000000 27856924077346217956718939680)
    (Row.mk 85687 61440 57131 40960 12350651297 2000000000 18572481837857995124333705628)
    (Row.mk 57131 40960 42853 30720 30878147507 5000000000 13930260715167072938690096483)
    (Row.mk 42853 30720 171431 122880 30878147507 5000000000 55724640195977637862399300918)
    (Row.mk 171431 122880 5715 4096 30878147507 5000000000 1857607917316810196756377397) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
end
