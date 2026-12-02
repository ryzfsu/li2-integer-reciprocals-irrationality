/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35681 20480 42821 24576 3820687423 625000000 12755656235321767965171413079)
    (Row.mk 42821 24576 53531 30720 3820687423 625000000 15945464211059082861434716476)
    (Row.mk 53531 30720 71381 40960 3820687423 625000000 21261810834668714255201188015)
    (Row.mk 71381 40960 107081 61440 61135056461 10000000000 31894504077959797580016659930)
    (Row.mk 107081 61440 214181 122880 61135056461 10000000000 63792583799978009704448714298)
    (Row.mk 214181 122880 1785 1024 61135056461 10000000000 531634661968189226459951776) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
end
