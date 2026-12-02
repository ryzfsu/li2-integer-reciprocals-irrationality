/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23521 20480 28229 24576 57427731507 10000000000 9994761677349186733538205976)
    (Row.mk 28229 24576 35291 30720 57427731507 10000000000 12494356963059397529924647139)
    (Row.mk 35291 30720 47061 40960 57427731507 10000000000 16660349100465438507688044543)
    (Row.mk 47061 40960 70601 61440 57439857541 10000000000 24992333367112828969333742971)
    (Row.mk 70601 61440 141221 122880 57439857541 10000000000 49988286150729164383785289136)
    (Row.mk 141221 122880 1177 1024 57439857541 10000000000 416599212924253173604003172) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
end
