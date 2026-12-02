/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35529 20480 213193 122880 61066867763 10000000000 63606639863883284164364024535)
    (Row.mk 213193 122880 53303 30720 61066867763 10000000000 15902553977559812923794558939)
    (Row.mk 53303 30720 71077 40960 61066867763 10000000000 21204597316224586483167585997)
    (Row.mk 71077 40960 21325 12288 61070831493 10000000000 6361736797918814326276357436)
    (Row.mk 21325 12288 213269 122880 61070831493 10000000000 63620944001783738667087816704)
    (Row.mk 213269 122880 8887 5120 61070831493 10000000000 2651021667352578370474610951) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
end
