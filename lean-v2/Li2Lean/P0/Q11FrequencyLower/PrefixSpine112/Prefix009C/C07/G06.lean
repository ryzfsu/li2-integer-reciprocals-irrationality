/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6779 4096 203389 122880 15123869663 2500000000 61760311632124989245084316498)
    (Row.mk 203389 122880 12713 7680 15123869663 2500000000 3860243246961919228731141329)
    (Row.mk 12713 7680 67809 40960 15123869663 2500000000 20589157420667707985206259008)
    (Row.mk 67809 40960 101723 61440 12099604277 2000000000 30885526281981871397202205597)
    (Row.mk 101723 61440 40693 24576 12099604277 2000000000 12354926571454813697030513499)
    (Row.mk 40693 24576 16957 10240 12099604277 2000000000 5148184428494633748716978782) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C07
end
