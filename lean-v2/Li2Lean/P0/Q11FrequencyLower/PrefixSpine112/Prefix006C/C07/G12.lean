/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13309 10240 159727 122880 60651191733 10000000000 53506357141223214218714819069)
    (Row.mk 159727 122880 79873 61440 60651191733 10000000000 26754981089775245487349811528)
    (Row.mk 79873 61440 10651 8192 60651191733 10000000000 3567571146971380956893515781)
    (Row.mk 10651 8192 19973 15360 60658591761 10000000000 6689646527035821690619609959)
    (Row.mk 19973 15360 159803 122880 60658591761 10000000000 53520777214700756925031423499)
    (Row.mk 159803 122880 26637 20480 60658591761 10000000000 8920730366635992042514402351) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
end
