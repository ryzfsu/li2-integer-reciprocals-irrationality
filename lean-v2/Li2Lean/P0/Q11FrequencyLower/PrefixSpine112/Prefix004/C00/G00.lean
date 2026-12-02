/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 39 40 119827 122880 13008781741 2500000000 45901565175449550122318602469)
    (Row.mk 119827 122880 59923 61440 13008781741 2500000000 22952602738449760687277462189)
    (Row.mk 59923 61440 7991 8192 13008781741 2500000000 3060589717151527885600126669)
    (Row.mk 7991 8192 29971 30720 5205177097 1000000000 11478121504143688542312902344)
    (Row.mk 29971 30720 119903 122880 5205177097 1000000000 45916126254810040730045241156)
    (Row.mk 119903 122880 19987 20480 5205177097 1000000000 7653294411997298007989625756) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
end
