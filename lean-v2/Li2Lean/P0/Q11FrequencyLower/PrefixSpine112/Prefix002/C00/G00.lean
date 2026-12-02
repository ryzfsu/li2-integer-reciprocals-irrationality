/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 59 80 90643 122880 41909176981 10000000000 40281717521987242417043779053)
    (Row.mk 90643 122880 45331 61440 41909176981 10000000000 20142698638707968018853511545)
    (Row.mk 45331 61440 30227 40960 41909176981 10000000000 13429692333886611870228724391)
    (Row.mk 30227 40960 4535 6144 41932285761 10000000000 2014637834736374248131120309)
    (Row.mk 4535 6144 90719 122880 41932285761 10000000000 40296436356627424727044583915)
    (Row.mk 90719 122880 15123 20480 41932285761 10000000000 6716685997894698724315514342) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
end
