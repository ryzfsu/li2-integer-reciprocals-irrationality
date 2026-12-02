/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34807 20480 208861 122880 60784872291 10000000000 62791091787943594690338579244)
    (Row.mk 208861 122880 2611 1536 60784872291 10000000000 784933370948536995859352785)
    (Row.mk 2611 1536 69633 40960 60784872291 10000000000 20932749185196066333441856035)
    (Row.mk 69633 40960 104459 61440 30394156957 5000000000 31400912713530360001485708769)
    (Row.mk 104459 61440 208937 122880 30394156957 5000000000 62805403290301929670662749559)
    (Row.mk 208937 122880 17413 10240 30394156957 5000000000 5234081762109436222795568589) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
end
