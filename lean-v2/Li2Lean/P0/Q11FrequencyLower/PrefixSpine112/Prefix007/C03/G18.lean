/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27549 20480 165313 122880 12257952051 2000000000 54565676315407388268757379797)
    (Row.mk 165313 122880 41333 30720 12257952051 2000000000 13642319388570699634266659009)
    (Row.mk 41333 30720 55117 40960 12257952051 2000000000 18190959593537056886188294666)
    (Row.mk 55117 40960 16537 12288 15323829577 2500000000 5457647999439498838032350094)
    (Row.mk 16537 12288 165389 122880 15323829577 2500000000 54580081195636734785248919393)
    (Row.mk 165389 122880 1723 1280 15323829577 2500000000 568580024836863461378202374) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
end
