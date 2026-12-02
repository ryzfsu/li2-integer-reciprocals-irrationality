/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10763 10240 25835 24576 54606529227 10000000000 9538028576879022203434736164)
    (Row.mk 25835 24576 64597 61440 54606529227 10000000000 23846886695650101549653148592)
    (Row.mk 64597 61440 43071 40960 54606529227 10000000000 15899134626470697755677257751)
    (Row.mk 43071 40960 8077 7680 27310615121 5000000000 2981314646795942032980484824)
    (Row.mk 8077 7680 129251 122880 27310615121 5000000000 47704664799273430560173408654)
    (Row.mk 129251 122880 4309 4096 27310615121 5000000000 1590276507701048523849058111) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
end
