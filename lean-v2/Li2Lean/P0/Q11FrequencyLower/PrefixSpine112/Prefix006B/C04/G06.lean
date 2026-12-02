/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25763 20480 154597 122880 11983492773 2000000000 52532500864738794067328341700)
    (Row.mk 154597 122880 19327 15360 11983492773 2000000000 6567013699606109855170520709)
    (Row.mk 19327 15360 10309 8192 11983492773 2000000000 3502647887659873101388354171)
    (Row.mk 10309 8192 77327 61440 2996316199 500000000 26271663509444672120383417628)
    (Row.mk 77327 61440 154673 122880 2996316199 500000000 52546935708825518329106856666)
    (Row.mk 154673 122880 12891 10240 2996316199 500000000 4379212032059126192242620993) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
end
