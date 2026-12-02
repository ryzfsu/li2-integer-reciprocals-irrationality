/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18439 10240 221287 122880 30840898289 5000000000 65129335211652681234360485249)
    (Row.mk 221287 122880 110653 61440 30840898289 5000000000 32566454000313521863757642435)
    (Row.mk 110653 61440 14755 8192 30840898289 5000000000 4342432052148175237166950937)
    (Row.mk 14755 8192 6917 3840 2467457863 400000000 2035626673638770307846927112)
    (Row.mk 6917 3840 221363 122880 2467457863 400000000 65143626323282321466221875114)
    (Row.mk 221363 122880 36897 20480 2467457863 400000000 10857866513791476165332416485) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
end
