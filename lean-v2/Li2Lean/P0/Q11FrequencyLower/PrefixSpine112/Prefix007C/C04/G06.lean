/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28803 20480 172837 122880 30911460583 5000000000 55990810465281687375621927372)
    (Row.mk 172837 122880 21607 15360 30911460583 5000000000 6999300865397700639743590088)
    (Row.mk 21607 15360 11525 8192 30911460583 5000000000 3733200224631221563023191359)
    (Row.mk 11525 8192 86447 61440 61825199471 10000000000 28000799902072039885733925571)
    (Row.mk 86447 61440 172913 122880 61825199471 10000000000 56005196227211110928022860287)
    (Row.mk 172913 122880 14411 10240 61825199471 10000000000 4667399386555971097082024180) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
end
