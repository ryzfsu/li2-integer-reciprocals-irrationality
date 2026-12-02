/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 313 512 75139 122880 17517669977 5000000000 37267801054521014216924904602)
    (Row.mk 75139 122880 37579 61440 17517669977 5000000000 18635754713142900271900267737)
    (Row.mk 37579 61440 25059 40960 17517669977 5000000000 12425072586224158294536864671)
    (Row.mk 25059 40960 18799 30720 876576039 250000000 9319731512923197171243220110)
    (Row.mk 18799 30720 15043 24576 876576039 250000000 7456526861071697719275980284)
    (Row.mk 15043 24576 12539 20480 876576039 250000000 6214390419946886078118306706) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
end
