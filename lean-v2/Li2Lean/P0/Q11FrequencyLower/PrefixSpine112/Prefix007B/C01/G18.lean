/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5601 4096 168049 122880 49225899 8000000 55084126728298444111241113895)
    (Row.mk 168049 122880 42017 30720 49225899 8000000 13771931546413290540023396274)
    (Row.mk 42017 30720 56029 40960 49225899 8000000 18363775210270590462484861330)
    (Row.mk 56029 40960 84053 61440 30768441117 5000000000 27547462531888331085460313192)
    (Row.mk 84053 61440 33625 24576 30768441117 5000000000 11019704896910044851072934618)
    (Row.mk 33625 24576 3503 2560 30768441117 5000000000 1147960914440309307357251553) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
end
