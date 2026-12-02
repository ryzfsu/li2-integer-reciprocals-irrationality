/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1291 1024 154939 122880 1199407883 200000000 52597455893769249334569020650)
    (Row.mk 154939 122880 77479 61440 1199407883 200000000 26300532186613165158321253583)
    (Row.mk 77479 61440 51659 40960 1199407883 200000000 17534890946224856458424146227)
    (Row.mk 51659 40960 38749 30720 59979161967 10000000000 13152070322529212290134143776)
    (Row.mk 38749 30720 31003 24576 59979161967 10000000000 10522377945511210304096995824)
    (Row.mk 31003 24576 25839 20480 59979161967 10000000000 8769249691832509583570451360) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C05
end
