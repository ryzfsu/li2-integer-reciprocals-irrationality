/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28347 20480 170101 122880 15419887469 2500000000 55472798138133787258649108637)
    (Row.mk 170101 122880 4253 3072 15419887469 2500000000 1386909907299807658262935690)
    (Row.mk 4253 3072 56713 40960 15419887469 2500000000 18493331477969754765669565599)
    (Row.mk 56713 40960 85079 61440 15420794453 2500000000 27741796281943492204406402135)
    (Row.mk 85079 61440 170177 122880 15420794453 2500000000 55487190681927789306296371071)
    (Row.mk 170177 122880 14183 10240 15420794453 2500000000 4624232399002833418308801730) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
end
