/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24737 20480 148441 122880 58873603253 10000000000 51362514394577494171743359901)
    (Row.mk 148441 122880 7423 6144 58873603253 10000000000 2568306391984882566617827554)
    (Row.mk 7423 6144 49493 40960 58873603253 10000000000 17123247089924694955481679346)
    (Row.mk 49493 40960 74249 61440 14721008173 2500000000 25686677342404984574869028641)
    (Row.mk 74249 61440 148517 122880 14721008173 2500000000 51376968084808477651720285588)
    (Row.mk 148517 122880 6189 5120 14721008173 2500000000 2140857561240532622331658065) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
end
