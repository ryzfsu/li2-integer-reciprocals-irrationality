/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2477 2560 23783 24576 51767218231 10000000000 9145361164226434509995004693)
    (Row.mk 23783 24576 59467 61440 51767218231 10000000000 22865223570092635683024519067)
    (Row.mk 59467 61440 39651 40960 51767218231 10000000000 15244696145973079889079103156)
    (Row.mk 39651 40960 29743 30720 25892025523 5000000000 11434432428584792316296902241)
    (Row.mk 29743 30720 118991 122880 25892025523 5000000000 45741370969450150320397885367)
    (Row.mk 118991 122880 3967 4096 25892025523 5000000000 1524833740108575711429904377) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
end
