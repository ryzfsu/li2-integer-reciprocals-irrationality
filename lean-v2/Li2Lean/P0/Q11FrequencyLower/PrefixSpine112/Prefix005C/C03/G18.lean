/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23901 20480 28685 24576 57902751029 10000000000 10081605723311050450756943378)
    (Row.mk 28685 24576 35861 30720 57902751029 10000000000 12602911536784604301792070097)
    (Row.mk 35861 30720 47821 40960 57902751029 10000000000 16805087887269025002550050864)
    (Row.mk 47821 40960 71741 61440 5791436123 1000000000 25209440580282325607482893549)
    (Row.mk 71741 61440 143501 122880 5791436123 1000000000 50422498643414570390736099841)
    (Row.mk 143501 122880 299 256 5791436123 1000000000 105054408563250533539242271) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
end
