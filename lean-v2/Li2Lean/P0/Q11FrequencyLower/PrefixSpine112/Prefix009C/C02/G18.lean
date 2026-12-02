/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33553 20480 201337 122880 60411795861 10000000000 61373585891230101592790737303)
    (Row.mk 201337 122880 50339 30720 60411795861 10000000000 15344291788496396066301852341)
    (Row.mk 50339 30720 13425 8192 60411795861 10000000000 4092049893861544270769150631)
    (Row.mk 13425 8192 100697 61440 12082780651 2000000000 30692164826522192165426006804)
    (Row.mk 100697 61440 201413 122880 12082780651 2000000000 61387910889350788058281103383)
    (Row.mk 201413 122880 8393 5120 12082780651 2000000000 2557978838201829911046668073) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
end
