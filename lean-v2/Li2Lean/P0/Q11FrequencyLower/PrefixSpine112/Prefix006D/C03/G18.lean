/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26941 20480 32333 24576 12178588607 2000000000 10774800592920773369780033339)
    (Row.mk 32333 24576 40421 30720 12178588607 2000000000 13469401664834644446629185894)
    (Row.mk 40421 30720 53901 40960 12178588607 2000000000 17960403447012263548703426165)
    (Row.mk 53901 40960 80861 61440 60899740423 10000000000 26942407004850560486458588565)
    (Row.mk 80861 61440 161741 122880 60899740423 10000000000 53888417665334183603079947813)
    (Row.mk 161741 122880 337 256 60899740423 10000000000 112275044391538734716438759) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
end
