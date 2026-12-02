/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1651 2048 99079 122880 4517839313 1000000000 41912580934080632253639084527)
    (Row.mk 99079 122880 49549 61440 4517839313 1000000000 20958123819880064118746606815)
    (Row.mk 49549 61440 33039 40960 4517839313 1000000000 13973304772584999852569024444)
    (Row.mk 33039 40960 1549 1920 2824967731 625000000 655055952626132971695617001)
    (Row.mk 1549 1920 19831 24576 2824967731 625000000 8385449518143984301666340936)
    (Row.mk 19831 24576 16529 20480 2824967731 625000000 6988485697617415383481713574) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
end
