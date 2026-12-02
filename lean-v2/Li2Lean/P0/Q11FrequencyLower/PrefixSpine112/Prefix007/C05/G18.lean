/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27701 20480 33245 24576 191800569 31250000 10947704334239618294648972720)
    (Row.mk 33245 24576 41561 30720 191800569 31250000 13685530577651473394585895118)
    (Row.mk 41561 30720 55421 40960 191800569 31250000 18248574312528377362751056465)
    (Row.mk 55421 40960 83141 61440 61381403689 10000000000 27374661776069129561056795192)
    (Row.mk 83141 61440 166301 122880 61381403689 10000000000 54752924154267726145586844344)
    (Row.mk 166301 122880 693 512 61381403689 10000000000 228152186433233266546155786) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
end
