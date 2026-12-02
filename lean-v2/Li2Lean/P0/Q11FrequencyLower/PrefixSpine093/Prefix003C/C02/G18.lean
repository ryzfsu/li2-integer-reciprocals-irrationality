/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18961 20480 22757 24576 50203797113 10000000000 8948570488843201565155010363)
    (Row.mk 22757 24576 28451 30720 50203797113 10000000000 11186624927838427779052426184)
    (Row.mk 28451 30720 37941 40960 50203797113 10000000000 14916715651911582951614898314)
    (Row.mk 37941 40960 56921 61440 50221696973 10000000000 22376897088682342378403954043)
    (Row.mk 56921 61440 113861 122880 50221696973 10000000000 44757441376249080689009432242)
    (Row.mk 113861 122880 949 1024 50221696973 10000000000 373009071269945805591023386) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
end
