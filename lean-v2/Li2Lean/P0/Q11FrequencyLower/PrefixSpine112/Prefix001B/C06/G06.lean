/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2751 4096 82549 122880 19237658721 5000000000 38711189925200651856700918589)
    (Row.mk 82549 122880 10321 15360 19237658721 5000000000 4839360473260835918811959578)
    (Row.mk 10321 15360 27529 40960 19237658721 5000000000 12906192537278917464038168921)
    (Row.mk 27529 40960 41303 61440 38500611529 10000000000 19361135701230451068489507663)
    (Row.mk 41303 61440 16525 24576 38500611529 10000000000 7745193031593837561711165752)
    (Row.mk 16525 24576 6887 10240 38500611529 10000000000 3227471573197638058360230472) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
end
