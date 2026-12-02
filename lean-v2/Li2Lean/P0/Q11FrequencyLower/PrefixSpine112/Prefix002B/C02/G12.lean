/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7951 10240 95431 122880 21900604709 5000000000 41208051645223979691844061233)
    (Row.mk 95431 122880 9545 12288 21900604709 5000000000 4121172380411914693727791965)
    (Row.mk 9545 12288 31823 40960 21900604709 5000000000 13738465311295151336952175669)
    (Row.mk 31823 40960 373 480 136947337 31250000 161011984509885492264779774)
    (Row.mk 373 480 95507 122880 136947337 31250000 41222740106062625235562237135)
    (Row.mk 95507 122880 15921 20480 136947337 31250000 6871068691414841849218760366) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
end
