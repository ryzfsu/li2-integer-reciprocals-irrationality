/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19607 20480 117661 122880 25696954149 5000000000 45486431370413139192768991451)
    (Row.mk 117661 122880 1471 1536 25696954149 5000000000 568625926348377366897076434)
    (Row.mk 1471 1536 39233 40960 25696954149 5000000000 15164572274556121438035859740)
    (Row.mk 39233 40960 58859 61440 25705500509 5000000000 22748679758906433195030277953)
    (Row.mk 58859 61440 117737 122880 25705500509 5000000000 45501002190308896193037930113)
    (Row.mk 117737 122880 9813 10240 25705500509 5000000000 3792053736763471053358518399) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
end
