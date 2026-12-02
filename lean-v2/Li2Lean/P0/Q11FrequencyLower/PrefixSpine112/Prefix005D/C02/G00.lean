/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3047 2560 29255 24576 14616781399 2500000000 10190096445583483736151826794)
    (Row.mk 29255 24576 73147 61440 14616781399 2500000000 25477048704531127889641261230)
    (Row.mk 73147 61440 48771 40960 14616781399 2500000000 16985904191598488592933564883)
    (Row.mk 48771 40960 36583 30720 29239036821 5000000000 12740331931280082138449744376)
    (Row.mk 36583 30720 146351 122880 29239036821 5000000000 50964942860040123034166135723)
    (Row.mk 146351 122880 4879 4096 29239036821 5000000000 1698951932651937573517975992) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C02
end
