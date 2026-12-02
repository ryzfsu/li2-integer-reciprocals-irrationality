/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26371 20480 31649 24576 30226407339 5000000000 10645024586098605215995996467)
    (Row.mk 31649 24576 19783 15360 30226407339 5000000000 6653591126889571063876640882)
    (Row.mk 19783 15360 52761 40960 30226407339 5000000000 17744111695407006121109832791)
    (Row.mk 52761 40960 79151 61440 60460654723 10000000000 26617970571904561443351956474)
    (Row.mk 79151 61440 158321 122880 60460654723 10000000000 53239547187883628576300850657)
    (Row.mk 158321 122880 2639 2048 60460654723 10000000000 887385886974121352882282796) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
end
