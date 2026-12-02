/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 483 320 185491 122880 60812952539 10000000000 58383584874075040526323969607)
    (Row.mk 185491 122880 18551 12288 60812952539 10000000000 5838717406600309575386182526)
    (Row.mk 18551 12288 61843 40960 60812952539 10000000000 19463587749229334208738740972)
    (Row.mk 61843 40960 46387 30720 12160525739 2000000000 14598588104782912478605368485)
    (Row.mk 46387 30720 185567 122880 12160525739 2000000000 58397941580335925919783327710)
    (Row.mk 185567 122880 30931 20480 12160525739 2000000000 9733588455217119745671103775) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
end
