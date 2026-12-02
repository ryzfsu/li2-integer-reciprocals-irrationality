/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3997 2560 38375 24576 60305964293 10000000000 11917797694446593778026909916)
    (Row.mk 38375 24576 95947 61440 60305964293 10000000000 29796287162947541791313973806)
    (Row.mk 95947 61440 63971 40960 60305964293 10000000000 19865386723307712437534232942)
    (Row.mk 63971 40960 47983 30720 2412183893 400000000 14899936501079717248041467691)
    (Row.mk 47983 30720 191951 122880 2412183893 400000000 59603331829084017110290773329)
    (Row.mk 191951 122880 6399 4096 2412183893 400000000 1986897254807343991098234743) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
end
