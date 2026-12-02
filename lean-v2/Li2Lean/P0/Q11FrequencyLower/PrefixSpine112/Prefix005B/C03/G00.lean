/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5809 5120 27887 24576 57058046373 10000000000 9929597832102030210867462572)
    (Row.mk 27887 24576 69727 61440 57058046373 10000000000 24825805055313556759882118977)
    (Row.mk 69727 61440 46491 40960 57058046373 10000000000 16551743681362498827932643299)
    (Row.mk 46491 40960 34873 30720 57070552443 10000000000 12414712990223735887138967349)
    (Row.mk 34873 30720 139511 122880 57070552443 10000000000 49662472861053097236773064084)
    (Row.mk 139511 122880 4651 4096 57070552443 10000000000 1655536458152186633073590782) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
end
