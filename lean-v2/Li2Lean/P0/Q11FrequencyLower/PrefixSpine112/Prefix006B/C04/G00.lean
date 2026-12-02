/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1609 1280 154483 122880 59899697671 10000000000 52510848176637735102862220926)
    (Row.mk 154483 122880 77251 61440 59899697671 10000000000 26257228496586953758048138387)
    (Row.mk 77251 61440 51507 40960 59899697671 10000000000 17506021931877271019526997578)
    (Row.mk 51507 40960 7727 6144 59908588417 10000000000 2626083729200717685709118938)
    (Row.mk 7727 6144 154559 122880 59908588417 10000000000 52525283358324430657917651981)
    (Row.mk 154559 122880 25763 20480 59908588417 10000000000 8754815353094157376040142219) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
end
