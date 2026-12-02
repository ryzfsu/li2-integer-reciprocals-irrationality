/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14069 10240 168847 122880 3849584577 625000000 55235293463717800762842035163)
    (Row.mk 168847 122880 84433 61440 3849584577 625000000 27619446205443411701547947918)
    (Row.mk 84433 61440 11259 8192 3849584577 625000000 3682832756397306048629501015)
    (Row.mk 11259 8192 21113 15360 12319506053 2000000000 6905761283617308340823561434)
    (Row.mk 21113 15360 168923 122880 12319506053 2000000000 55249689179825814755344798123)
    (Row.mk 168923 122880 28157 20480 12319506053 2000000000 9208881346437332925472523977) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
end
