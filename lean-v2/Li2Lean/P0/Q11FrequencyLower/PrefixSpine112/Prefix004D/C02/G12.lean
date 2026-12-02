/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10991 10240 131911 122880 27649348639 5000000000 48212744452545555204886005698)
    (Row.mk 131911 122880 13193 12288 27649348639 5000000000 4821637229677123115023471600)
    (Row.mk 13193 12288 43983 40960 27649348639 5000000000 16073333374269394322022334207)
    (Row.mk 43983 40960 1031 960 55312823709 10000000000 376747093208285278305533331)
    (Row.mk 1031 960 131987 122880 55312823709 10000000000 48227255720332332836354764248)
    (Row.mk 131987 122880 22001 20480 55312823709 10000000000 8038480581971289510926890504) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
end
