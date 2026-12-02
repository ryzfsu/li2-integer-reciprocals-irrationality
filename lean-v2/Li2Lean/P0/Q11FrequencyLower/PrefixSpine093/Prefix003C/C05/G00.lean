/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4783 5120 114811 122880 25262085697 5000000000 44939772442283930532919184338)
    (Row.mk 114811 122880 11483 12288 25262085697 5000000000 4494341848847777298267188828)
    (Row.mk 11483 12288 38283 40960 25262085697 5000000000 14982354837404254983101525550)
    (Row.mk 38283 40960 28717 30720 50541856883 10000000000 11237677628373592863058574018)
    (Row.mk 28717 30720 114887 122880 50541856883 10000000000 44954356492328055704277208782)
    (Row.mk 114887 122880 19151 20480 50541856883 10000000000 7493000408119879852068072042) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
end
