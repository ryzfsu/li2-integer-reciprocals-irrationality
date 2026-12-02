/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13727 10240 164743 122880 61233052607 10000000000 54457633302425716146236949248)
    (Row.mk 164743 122880 82381 61440 61233052607 10000000000 27230617459435258344914676972)
    (Row.mk 82381 61440 54927 40960 61233052607 10000000000 18154945507564485572988052013)
    (Row.mk 54927 40960 515 384 61238814931 10000000000 170213869105928250033292616)
    (Row.mk 515 384 164819 122880 61238814931 10000000000 54472039692483769670957918112)
    (Row.mk 164819 122880 27473 20480 61238814931 10000000000 9079273543076024689202092059) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
end
