/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6171 4096 185149 122880 30440213991 5000000000 58318977665635663495777972153)
    (Row.mk 185149 122880 11573 7680 30440213991 5000000000 3645160440141494083701413736)
    (Row.mk 11573 7680 61729 40960 30440213991 5000000000 19442052136204973485540770320)
    (Row.mk 61729 40960 92603 61440 15217111989 2500000000 29164872882345303049719064342)
    (Row.mk 92603 61440 37045 24576 15217111989 2500000000 11666667022098571809347044067)
    (Row.mk 37045 24576 15437 10240 15217111989 2500000000 4861410370501964633777622191) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
end
