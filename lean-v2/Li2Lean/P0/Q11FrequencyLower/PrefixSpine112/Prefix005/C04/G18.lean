/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22761 20480 27317 24576 14104204247 2500000000 9820931178507278999183579229)
    (Row.mk 27317 24576 34151 30720 14104204247 2500000000 12277069845758114301371568910)
    (Row.mk 34151 30720 45541 40960 14104204247 2500000000 16370634285437646224059870118)
    (Row.mk 45541 40960 68321 61440 14107486389 2500000000 24557763156190824804230522455)
    (Row.mk 68321 61440 136661 122880 14107486389 2500000000 49119149751242399084399841209)
    (Row.mk 136661 122880 1139 1024 14107486389 2500000000 409356443107491625234217139) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
end
