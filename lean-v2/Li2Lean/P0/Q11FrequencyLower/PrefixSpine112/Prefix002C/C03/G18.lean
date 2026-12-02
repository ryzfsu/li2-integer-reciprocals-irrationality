/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3321 4096 99649 122880 1418397321 312500000 42022570091074547745097027579)
    (Row.mk 99649 122880 24917 30720 1418397321 312500000 10506558992341156459131090904)
    (Row.mk 24917 30720 33229 40960 1418397321 312500000 14009967273395624695556008229)
    (Row.mk 33229 40960 49853 61440 5676209383 1250000000 21016783821774239553266750712)
    (Row.mk 49853 61440 19945 24576 5676209383 1250000000 8407446687891324989298112541)
    (Row.mk 19945 24576 1039 1280 5676209383 1250000000 437926033415817636431630922) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
end
