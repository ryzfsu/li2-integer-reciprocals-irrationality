/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22191 20480 26633 24576 55606694617 10000000000 9690428668713935812320432477)
    (Row.mk 26633 24576 2081 1920 55606694617 10000000000 757121406188868937022927070)
    (Row.mk 2081 1920 44401 40960 55606694617 10000000000 16153132210228359143435933275)
    (Row.mk 44401 40960 66611 61440 55620555631 10000000000 24231511623683049286226312506)
    (Row.mk 66611 61440 133241 122880 55620555631 10000000000 48466649846134697300203243076)
    (Row.mk 133241 122880 2221 2048 55620555631 10000000000 807837940449914904905104094) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
end
