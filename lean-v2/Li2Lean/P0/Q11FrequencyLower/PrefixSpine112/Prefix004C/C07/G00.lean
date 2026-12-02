/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5429 5120 26063 24576 10979656557 2000000000 9581588036185313151473605556)
    (Row.mk 26063 24576 65167 61440 10979656557 2000000000 23955784783894710075927112409)
    (Row.mk 65167 61440 43451 40960 10979656557 2000000000 15971732978704733163158114843)
    (Row.mk 43451 40960 32593 30720 27456372531 5000000000 11979707071476278996828567168)
    (Row.mk 32593 30720 130391 122880 27456372531 5000000000 47922457617166380564924062573)
    (Row.mk 130391 122880 4347 4096 27456372531 5000000000 1597536230996740094827518567) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
end
