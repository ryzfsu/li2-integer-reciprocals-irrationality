/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1481 1024 177739 122880 61889074633 10000000000 56918317817600773431131174496)
    (Row.mk 177739 122880 88879 61440 61889074633 10000000000 28460955675929868855199749075)
    (Row.mk 88879 61440 59259 40960 61889074633 10000000000 18975168291687996882254238155)
    (Row.mk 59259 40960 44449 30720 15472006547 2500000000 14232274596803906413175830323)
    (Row.mk 44449 30720 35563 24576 15472006547 2500000000 11386538377663347121146559662)
    (Row.mk 35563 24576 29639 20480 15472006547 2500000000 9489380896394902141427415313) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
end
