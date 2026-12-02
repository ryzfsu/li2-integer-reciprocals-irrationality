/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6379 5120 30623 24576 2984088573 500000000 10450195239848272335048988326)
    (Row.mk 30623 24576 76567 61440 2984088573 500000000 26127293018545972314335704937)
    (Row.mk 76567 61440 51051 40960 2984088573 500000000 17419398620217724517803325578)
    (Row.mk 51051 40960 38293 30720 59691024577 10000000000 13065451417482002357265613467)
    (Row.mk 38293 30720 153191 122880 59691024577 10000000000 52265415464919412405491257915)
    (Row.mk 153191 122880 5107 4096 59691024577 10000000000 1742300841521011393437133941) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
end
