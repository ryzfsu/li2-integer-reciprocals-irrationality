/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5771 5120 138523 122880 28428121191 5000000000 49474163895073061282420716168)
    (Row.mk 138523 122880 69271 61440 28428121191 5000000000 24738892824505986832023021490)
    (Row.mk 69271 61440 46187 40960 28428121191 5000000000 16493802462039378763664457711)
    (Row.mk 46187 40960 6929 6144 56868949029 10000000000 2474251455319762252823721043)
    (Row.mk 6929 6144 138599 122880 56868949029 10000000000 49488650809846994754625855383)
    (Row.mk 138599 122880 23103 20480 56868949029 10000000000 8248712082746179846820666782) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
end
