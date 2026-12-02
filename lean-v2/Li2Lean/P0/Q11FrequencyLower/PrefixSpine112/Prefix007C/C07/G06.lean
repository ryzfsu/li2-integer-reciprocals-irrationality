/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29031 20480 34841 24576 30934405797 5000000000 11249945176716277839556489695)
    (Row.mk 34841 24576 10889 7680 30934405797 5000000000 3515832594438454231943354530)
    (Row.mk 10889 7680 58081 40960 30934405797 5000000000 18752305708998521503133276314)
    (Row.mk 58081 40960 87131 61440 12374062213 2000000000 28130256365762237795980571575)
    (Row.mk 87131 61440 174281 122880 12374062213 2000000000 56264108324604196389696254682)
    (Row.mk 174281 122880 2905 2048 12374062213 2000000000 937795065103948696089471251) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
end
