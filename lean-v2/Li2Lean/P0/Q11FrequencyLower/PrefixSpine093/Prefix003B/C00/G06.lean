/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18163 20480 108997 122880 48657396671 10000000000 43823000346995815482861519068)
    (Row.mk 108997 122880 13627 15360 48657396671 10000000000 5478331691412470429477500432)
    (Row.mk 13627 15360 7269 8192 48657396671 10000000000 2922020446092259465674318134)
    (Row.mk 7269 8192 54527 61440 1947052279 400000000 21916979913627128316385105647)
    (Row.mk 54527 61440 109073 122880 1947052279 400000000 43837612938916910822179022436)
    (Row.mk 109073 122880 9091 10240 1947052279 400000000 3653438835531492161582778542) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
end
