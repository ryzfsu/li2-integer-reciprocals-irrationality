/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4157 4096 124729 122880 26711638137 5000000000 46840078094832182667016601974)
    (Row.mk 124729 122880 31187 30720 26711638137 5000000000 11710928280067401044831320207)
    (Row.mk 31187 30720 41589 40960 26711638137 5000000000 15615782708624013298530949827)
    (Row.mk 41589 40960 62393 61440 53438901831 10000000000 23425491555822053299741721831)
    (Row.mk 62393 61440 24961 24576 53438901831 10000000000 9370923615518083923359335112)
    (Row.mk 24961 24576 5201 5120 53438901831 10000000000 1952427209321483034002192752) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C02
end
