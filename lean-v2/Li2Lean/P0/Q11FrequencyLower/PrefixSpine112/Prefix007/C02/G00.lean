/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3427 2560 32903 24576 61209801859 10000000000 10882882583934139563594612608)
    (Row.mk 32903 24576 82267 61440 61209801859 10000000000 27209007343886681839838488809)
    (Row.mk 82267 61440 54851 40960 61209801859 10000000000 18140538814408023761845003721)
    (Row.mk 54851 40960 41143 30720 1530391117 250000000 13606304546506333120442971962)
    (Row.mk 41143 30720 164591 122880 1530391117 250000000 54428819916179658440921714929)
    (Row.mk 164591 122880 5487 4096 1530391117 250000000 1814414054456318655401890174) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
end
