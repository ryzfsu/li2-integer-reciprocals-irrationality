/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17669 20480 106033 122880 47657232941 10000000000 43252803040620431280988903731)
    (Row.mk 106033 122880 26513 30720 47657232941 10000000000 10814115019680712359818441620)
    (Row.mk 26513 30720 35357 40960 47657232941 10000000000 14420039030544997607226038407)
    (Row.mk 35357 40960 10609 12288 47676779923 10000000000 4326377407936324930087899755)
    (Row.mk 10609 12288 106109 122880 47676779923 10000000000 43267431041914004545944605070)
    (Row.mk 106109 122880 2211 2560 47676779923 10000000000 901480999568617542152137625) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
end
