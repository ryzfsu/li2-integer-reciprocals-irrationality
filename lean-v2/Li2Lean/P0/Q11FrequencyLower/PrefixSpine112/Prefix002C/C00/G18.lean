/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16377 20480 98281 122880 44881755491 10000000000 41758554199733259468874249035)
    (Row.mk 98281 122880 4915 6144 44881755491 10000000000 2088111103738045824427873286)
    (Row.mk 4915 6144 32773 40960 44881755491 10000000000 13921963307265500706762465703)
    (Row.mk 32773 40960 49169 61440 44903028903 10000000000 20884778870423695220210539720)
    (Row.mk 49169 61440 98357 122880 44903028903 10000000000 41773225531920952879195882636)
    (Row.mk 98357 122880 4099 5120 44903028903 10000000000 1740703887292689925914186154) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
end
