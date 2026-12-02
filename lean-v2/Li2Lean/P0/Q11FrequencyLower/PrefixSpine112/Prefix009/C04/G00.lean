/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2027 1280 194611 122880 60274825191 10000000000 60105253047527269746069549377)
    (Row.mk 194611 122880 19463 12288 60274825191 10000000000 6010883753158444479584305693)
    (Row.mk 19463 12288 64883 40960 60274825191 10000000000 20037474002084556071343716415)
    (Row.mk 64883 40960 48667 30720 7534355301 1250000000 15029001617884154824388238616)
    (Row.mk 48667 30720 194687 122880 7534355301 1250000000 60119590927434976938436890360)
    (Row.mk 194687 122880 32451 20480 7534355301 1250000000 10020529228991736603990663403) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
end
