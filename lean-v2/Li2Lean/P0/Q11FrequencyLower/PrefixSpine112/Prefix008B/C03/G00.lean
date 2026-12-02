/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7633 5120 183211 122880 30723425141 5000000000 57952806915512592785169952927)
    (Row.mk 183211 122880 18323 12288 30723425141 5000000000 5795639735047096426679532157)
    (Row.mk 18323 12288 61083 40960 30723425141 5000000000 19319995924985360176829757663)
    (Row.mk 61083 40960 45817 30720 7679477841 1250000000 14490894547242471950877785677)
    (Row.mk 45817 30720 183287 122880 7679477841 1250000000 57967168592514331825257345077)
    (Row.mk 183287 122880 30551 20480 7679477841 1250000000 9661793164265226307902661043) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
end
