/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11741 20480 14093 24576 2042931517 625000000 7270862993924482934077849417)
    (Row.mk 14093 24576 17621 30720 2042931517 625000000 9089508349471145551016342443)
    (Row.mk 17621 30720 23501 40960 2042931517 625000000 12120583927908460207074693790)
    (Row.mk 23501 40960 35261 61440 32716539311 10000000000 18182735063578911367328041097)
    (Row.mk 35261 61440 70541 122880 32716539311 10000000000 36369188428194915887111457524)
    (Row.mk 70541 122880 147 256 32716539311 10000000000 75776888930936795738015162) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
end
