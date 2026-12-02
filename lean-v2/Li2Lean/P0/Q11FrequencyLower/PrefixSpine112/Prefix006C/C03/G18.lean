/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26333 20480 158017 122880 60421288761 10000000000 53181848859520265658498372823)
    (Row.mk 158017 122880 39509 30720 60421288761 10000000000 13296363776646869888386733777)
    (Row.mk 39509 30720 10537 8192 60421288761 10000000000 3545937422673504994484543730)
    (Row.mk 10537 8192 79037 61440 30214597527 5000000000 26596333780034154037638693094)
    (Row.mk 79037 61440 158093 122880 30214597527 5000000000 53196273766487434595420806716)
    (Row.mk 158093 122880 1647 1280 30214597527 5000000000 554165416243361555083742474) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
end
