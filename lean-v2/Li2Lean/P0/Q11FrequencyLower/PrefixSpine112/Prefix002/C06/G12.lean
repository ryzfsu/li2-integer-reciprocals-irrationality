/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7799 10240 93607 122880 2154599963 500000000 40855387572456477603223583984)
    (Row.mk 93607 122880 46813 61440 2154599963 500000000 20429531282202998598769453168)
    (Row.mk 46813 61440 6243 8192 2154599963 500000000 2724182501764392000400825320)
    (Row.mk 6243 8192 2927 3840 2694648399 625000000 1277075389332630925466910898)
    (Row.mk 2927 3840 93683 122880 2694648399 625000000 40870087360948986644841120564)
    (Row.mk 93683 122880 15617 20480 2694648399 625000000 6812293705564721458639857257) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
end
