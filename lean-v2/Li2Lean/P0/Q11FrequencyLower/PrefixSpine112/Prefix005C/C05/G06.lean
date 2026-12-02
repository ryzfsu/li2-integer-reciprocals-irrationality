/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4803 4096 144109 122880 29020605387 5000000000 50538249715809525542253716981)
    (Row.mk 144109 122880 563 480 29020605387 5000000000 197429166701646213866376433)
    (Row.mk 563 480 48049 40960 29020605387 5000000000 16848494539880507588799060630)
    (Row.mk 48049 40960 72083 61440 58052663923 10000000000 25274550273936595725429509001)
    (Row.mk 72083 61440 28837 24576 58052663923 10000000000 10110543492063965135405586857)
    (Row.mk 28837 24576 12017 10240 58052663923 10000000000 4213027863082067777848008373) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
end
