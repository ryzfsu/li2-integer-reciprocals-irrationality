/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3921 2560 188227 122880 60482645097 10000000000 58900323960741750263271299642)
    (Row.mk 188227 122880 94123 61440 60482645097 10000000000 29451955848438409600800495190)
    (Row.mk 94123 61440 12551 8192 60482645097 10000000000 3927166628202397166024075204)
    (Row.mk 12551 8192 47071 30720 30239087337 5000000000 14727771784805246938221463742)
    (Row.mk 47071 30720 188303 122880 30239087337 5000000000 58914674845433732163475080958)
    (Row.mk 188303 122880 31387 20480 30239087337 5000000000 9819710423612668741255713906) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
end
