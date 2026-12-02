/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3627 2048 217639 122880 12278541619 2000000000 64443221544005974953647311042)
    (Row.mk 217639 122880 108829 61440 12278541619 2000000000 32223397886263783914146776019)
    (Row.mk 108829 61440 72559 40960 12278541619 2000000000 21483456664477399259568793034)
    (Row.mk 72559 40960 6803 3840 7674635889 1250000000 2014185756460035374224810135)
    (Row.mk 6803 3840 43543 24576 7674635889 1250000000 12891503682479127460860559388)
    (Row.mk 43543 24576 36289 20480 7674635889 1250000000 10743515435076163394816374891) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
end
