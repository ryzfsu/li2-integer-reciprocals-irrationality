/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27929 20480 167593 122880 61495476269 10000000000 54997736086726457571058197423)
    (Row.mk 167593 122880 41903 30720 61495476269 10000000000 13750333959376637356005907737)
    (Row.mk 41903 30720 55877 40960 61495476269 10000000000 18334978525344324341180587994)
    (Row.mk 55877 40960 16765 12288 7687521067 1250000000 5500853530230813399638267149)
    (Row.mk 16765 12288 167669 122880 7687521067 1250000000 55012135016334437331480234393)
    (Row.mk 167669 122880 6987 5120 7687521067 1250000000 2292322279921428640839423556) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
end
