/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25953 20480 155737 122880 60091731697 10000000000 52749000002357046272712844446)
    (Row.mk 155737 122880 38939 30720 60091731697 10000000000 13188151973978888112041351238)
    (Row.mk 38939 30720 10385 8192 60091731697 10000000000 3517081051705706712626308190)
    (Row.mk 10385 8192 77897 61440 60100281651 10000000000 26379911820685020101664709345)
    (Row.mk 77897 61440 155813 122880 60100281651 10000000000 52763431493271719406640515065)
    (Row.mk 155813 122880 6493 5120 60100281651 10000000000 2198626638803895246917420622) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
end
