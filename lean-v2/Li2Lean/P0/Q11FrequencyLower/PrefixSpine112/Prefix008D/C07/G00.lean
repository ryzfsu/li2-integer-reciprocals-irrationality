/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8013 5120 192331 122880 60295974293 10000000000 59675046304637963262778632452)
    (Row.mk 192331 122880 19235 12288 60295974293 10000000000 5967863192756169955385965878)
    (Row.mk 19235 12288 64123 40960 60295974293 10000000000 19894072513630997416949795794)
    (Row.mk 64123 40960 48097 30720 7536859281 1250000000 14921450786158392536612464997)
    (Row.mk 48097 30720 192407 122880 7536859281 1250000000 59689388738785161613338027767)
    (Row.mk 192407 122880 32071 20480 7536859281 1250000000 9948829053891582434049112855) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
end
