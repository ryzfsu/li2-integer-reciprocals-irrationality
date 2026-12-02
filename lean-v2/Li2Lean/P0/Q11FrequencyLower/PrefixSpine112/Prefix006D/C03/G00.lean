/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6721 5120 161323 122880 30425888699 5000000000 53809134227151926713347592457)
    (Row.mk 161323 122880 80671 61440 30425888699 5000000000 26906369078495835558645828340)
    (Row.mk 80671 61440 53787 40960 30425888699 5000000000 17938780691249238698604275269)
    (Row.mk 53787 40960 8069 6144 7607335449 1250000000 2690997298871134499978778044)
    (Row.mk 8069 6144 161399 122880 7607335449 1250000000 53823549868019220465751760665)
    (Row.mk 161399 122880 26903 20480 7607335449 1250000000 8971192290923322403044333323) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
end
