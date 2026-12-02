/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11969 20480 71833 122880 33390914999 10000000000 36621934145976586117512384344)
    (Row.mk 71833 122880 17963 30720 33390914999 10000000000 9156412388209424737820149574)
    (Row.mk 17963 30720 23957 40960 33390914999 10000000000 12209788306066852525279753724)
    (Row.mk 23957 40960 7189 12288 16709965467 5000000000 3663308024207778838039363524)
    (Row.mk 7189 12288 71909 122880 16709965467 5000000000 36636795524482012491441964786)
    (Row.mk 71909 122880 2997 5120 16709965467 5000000000 1526687948559410240649438762) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
end
