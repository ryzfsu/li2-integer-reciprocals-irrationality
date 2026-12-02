/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26827 20480 160981 122880 3800622671 625000000 53744261249723329216108868238)
    (Row.mk 160981 122880 4025 3072 3800622671 625000000 1343696635387998152331543514)
    (Row.mk 4025 3072 53673 40960 3800622671 625000000 17917156522728463648539144470)
    (Row.mk 53673 40960 80519 61440 12163395331 2000000000 26877536853861182504379655771)
    (Row.mk 80519 61440 161057 122880 12163395331 2000000000 53758677834133488800346320993)
    (Row.mk 161057 122880 13423 10240 12163395331 2000000000 4480190162285116843363339919) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
end
