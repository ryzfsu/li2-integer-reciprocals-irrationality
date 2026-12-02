/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4821 5120 115723 122880 25402856509 5000000000 45114757420177766908531308140)
    (Row.mk 115723 122880 57871 61440 25402856509 5000000000 22559201197240114143497212833)
    (Row.mk 57871 61440 38587 40960 25402856509 5000000000 15040682448861378445096623162)
    (Row.mk 38587 40960 5789 6144 25411604209 5000000000 2256284613824743360319709863)
    (Row.mk 5789 6144 115799 122880 25411604209 5000000000 45129337184217801282719691606)
    (Row.mk 115799 122880 19303 20480 25411604209 5000000000 7522163678293052196142625132) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
end
