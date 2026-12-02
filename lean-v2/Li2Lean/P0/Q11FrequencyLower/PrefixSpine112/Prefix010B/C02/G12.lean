/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17679 10240 212167 122880 60996572987 10000000000 63413521560143705789158776940)
    (Row.mk 212167 122880 106093 61440 60996572987 10000000000 31708549018125329383075031564)
    (Row.mk 106093 61440 14147 8192 60996572987 10000000000 4228044966957570935606428549)
    (Row.mk 14147 8192 829 480 953131639 156250000 247750980330014741939237820)
    (Row.mk 829 480 212243 122880 953131639 156250000 63427827416612640508606016292)
    (Row.mk 212243 122880 35377 20480 953131639 156250000 10571900643458585913007091242) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
end
