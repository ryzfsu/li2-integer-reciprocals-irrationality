/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14943 10240 35867 24576 12367833559 2000000000 11444027271414365855797760354)
    (Row.mk 35867 24576 89677 61440 12367833559 2000000000 28611864484991016995497196448)
    (Row.mk 89677 61440 59791 40960 12367833559 2000000000 19075773857337175147657185989)
    (Row.mk 59791 40960 2803 1920 30918263209 5000000000 894233033799411761033036670)
    (Row.mk 2803 1920 179411 122880 30918263209 5000000000 57234506743436564330934751891)
    (Row.mk 179411 122880 5981 4096 30918263209 5000000000 1907936643761206944914333511) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
end
