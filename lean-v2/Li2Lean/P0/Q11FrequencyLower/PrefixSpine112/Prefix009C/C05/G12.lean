/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16881 10240 202591 122880 12092216197 2000000000 61609930389052606732803555261)
    (Row.mk 202591 122880 20261 12288 12092216197 2000000000 6161351107312040709781771836)
    (Row.mk 20261 12288 67543 40960 12092216197 2000000000 20539030582823796633377692249)
    (Row.mk 67543 40960 25331 15360 944741597 156250000 7702584051888384337412680009)
    (Row.mk 25331 15360 202667 122880 944741597 156250000 61624253073028980698001481172)
    (Row.mk 202667 122880 33781 20480 944741597 156250000 10271305620373104457024093083) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
end
