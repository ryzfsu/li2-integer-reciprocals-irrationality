/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7937 5120 190507 122880 60349900089 10000000000 59330781577008550353059055457)
    (Row.mk 190507 122880 95263 61440 60349900089 10000000000 29667184064460251798906033002)
    (Row.mk 95263 61440 12703 8192 60349900089 10000000000 3955863644738138248064151165)
    (Row.mk 12703 8192 47641 30720 60347610407 10000000000 14835385300866257611318940285)
    (Row.mk 47641 30720 190583 122880 60347610407 10000000000 59345127726101143060890069585)
    (Row.mk 190583 122880 31767 20480 60347610407 10000000000 9891452373163696737574627949) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
end
