/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36593 20480 219577 122880 15386032479 2500000000 64807753834606341923429750632)
    (Row.mk 219577 122880 54899 30720 15386032479 2500000000 16202831823169131833195341693)
    (Row.mk 54899 30720 14641 8192 15386032479 2500000000 4320993382883836878842305069)
    (Row.mk 14641 8192 109817 61440 6154865977 1000000000 32409237093175329053948128768)
    (Row.mk 109817 61440 219653 122880 6154865977 1000000000 64822047621957080467749343053)
    (Row.mk 219653 122880 9153 5120 6154865977 1000000000 2701067543753252431072093430) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
end
