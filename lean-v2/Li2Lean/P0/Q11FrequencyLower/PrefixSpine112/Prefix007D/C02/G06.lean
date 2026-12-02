/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29259 20480 175573 122880 61894952559 10000000000 56508581913853062079222322915)
    (Row.mk 175573 122880 21949 15360 61894952559 10000000000 7064022090276040714319721309)
    (Row.mk 21949 15360 58537 40960 61894952559 10000000000 18838590506422225973815104045)
    (Row.mk 58537 40960 17563 12288 1934236769 312500000 5651936630503027424974120149)
    (Row.mk 17563 12288 175649 122880 1934236769 312500000 56522961079501269694169364098)
    (Row.mk 175649 122880 14639 10240 1934236769 312500000 4710546320223484891208518348) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
end
