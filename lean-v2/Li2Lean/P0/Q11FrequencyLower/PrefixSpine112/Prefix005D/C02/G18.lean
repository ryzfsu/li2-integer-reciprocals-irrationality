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

theorem g18 : chainSix packedCoefficients
    (Row.mk 24433 20480 146617 122880 58532611693 10000000000 51015553133219030373260006882)
    (Row.mk 146617 122880 36659 30720 58532611693 10000000000 12754792009363907687314413048)
    (Row.mk 36659 30720 9777 8192 58532611693 10000000000 3401518861755966501645929907)
    (Row.mk 9777 8192 73337 61440 58543478799 10000000000 25513198899936946811973652292)
    (Row.mk 73337 61440 146693 122880 58543478799 10000000000 51030012658062081033014543420)
    (Row.mk 146693 122880 6113 5120 58543478799 10000000000 2126401145871138366658461114) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C02
end
