/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4385 4096 131569 122880 1104273723 200000000 48147440141524367008074438454)
    (Row.mk 131569 122880 32897 30720 1104273723 200000000 12037767078462615433791922896)
    (Row.mk 32897 30720 43869 40960 1104273723 200000000 16051565489304575857533956020)
    (Row.mk 43869 40960 65813 61440 55227884719 10000000000 24079162301859146088946688873)
    (Row.mk 65813 61440 26329 24576 55227884719 10000000000 9632390544253656388802132883)
    (Row.mk 26329 24576 2743 2560 55227884719 10000000000 1003449600428496291663877397) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
end
