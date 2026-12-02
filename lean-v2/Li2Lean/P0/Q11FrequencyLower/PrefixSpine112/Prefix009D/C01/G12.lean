/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17033 10240 40883 24576 30271461283 5000000000 12390727305361787917864250568)
    (Row.mk 40883 24576 102217 61440 30271461283 5000000000 30978608190470402343333699252)
    (Row.mk 102217 61440 68151 40960 30271461283 5000000000 20653598742166705863792348253)
    (Row.mk 68151 40960 25559 15360 60545659879 10000000000 7745547007936045510044012637)
    (Row.mk 25559 15360 204491 122880 60545659879 10000000000 61967955891907029583609201568)
    (Row.mk 204491 122880 6817 4096 60545659879 10000000000 2065717857058586639479398319) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
end
