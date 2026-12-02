/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10297 20480 61801 122880 5540633453 2000000000 34654074040634386010130942827)
    (Row.mk 61801 122880 3091 6144 5540633453 2000000000 1732890663083310154745409289)
    (Row.mk 3091 6144 20613 40960 5540633453 2000000000 11553850811240709112497498742)
    (Row.mk 20613 40960 30929 61440 27743354143 10000000000 17332645778409003546773934479)
    (Row.mk 30929 61440 61877 122880 27743354143 10000000000 34669030630969683674162309065)
    (Row.mk 61877 122880 2579 5120 27743354143 10000000000 1444698735674707972911247154) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
end
