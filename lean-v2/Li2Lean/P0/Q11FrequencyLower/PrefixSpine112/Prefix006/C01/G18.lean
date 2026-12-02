/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4993 4096 149809 122880 29560032469 5000000000 51622644179863219629991434897)
    (Row.mk 149809 122880 37457 30720 29560032469 5000000000 12906564137473816751780009032)
    (Row.mk 37457 30720 49949 40960 29560032469 5000000000 17209956301703282953621478152)
    (Row.mk 49949 40960 74933 61440 29565079451 5000000000 25816740622755037573532429703)
    (Row.mk 74933 61440 29977 24576 29565079451 5000000000 10327418714219810987713042375)
    (Row.mk 29977 24576 3123 2560 29565079451 5000000000 1075848039205831175531892010) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
end
