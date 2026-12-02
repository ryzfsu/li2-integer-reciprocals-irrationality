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

theorem g18 : chainSix packedCoefficients
    (Row.mk 33933 20480 203617 122880 60505716457 10000000000 61803274892526521543822761307)
    (Row.mk 203617 122880 50909 30720 60505716457 10000000000 15451713777012961176774254831)
    (Row.mk 50909 30720 13577 8192 60505716457 10000000000 4120695687662793230057275291)
    (Row.mk 13577 8192 101837 61440 60508303639 10000000000 30907007756599091607002753405)
    (Row.mk 101837 61440 203693 122880 60508303639 10000000000 61817595702822199084219834629)
    (Row.mk 203693 122880 1061 640 60508303639 10000000000 321985291061538780198316956) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C07
end
