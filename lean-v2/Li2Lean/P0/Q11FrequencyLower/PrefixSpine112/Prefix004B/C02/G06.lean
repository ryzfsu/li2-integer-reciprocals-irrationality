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

theorem g06 : chainSix packedCoefficients
    (Row.mk 20747 20480 124501 122880 53360656007 10000000000 46796456240771730630494338321)
    (Row.mk 124501 122880 3113 3072 53360656007 10000000000 1170002287614740557088785148)
    (Row.mk 3113 3072 41513 40960 53360656007 10000000000 15601242249505670936612181408)
    (Row.mk 41513 40960 62279 61440 5337632877 1000000000 23403680986279268266560957011)
    (Row.mk 62279 61440 124577 122880 5337632877 1000000000 46810997176718826312272873566)
    (Row.mk 124577 122880 10383 10240 5337632877 1000000000 3901219363416876128486368018) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C02
end
