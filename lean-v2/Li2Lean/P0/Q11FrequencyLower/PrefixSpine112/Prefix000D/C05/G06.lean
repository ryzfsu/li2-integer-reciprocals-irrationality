/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12463 20480 74797 122880 17434343999 5000000000 37201043615672264083821078658)
    (Row.mk 74797 122880 1169 1920 17434343999 5000000000 581324260910282048516630499)
    (Row.mk 1169 1920 4989 8192 17434343999 5000000000 2480564116083558424701017798)
    (Row.mk 4989 8192 37427 61440 34896516231 10000000000 18606085372335039081133449790)
    (Row.mk 37427 61440 74873 122880 34896516231 10000000000 37215879708519989916812655129)
    (Row.mk 74873 122880 6241 10240 34896516231 10000000000 3101632386067911685632204215) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
end
