/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1499 2048 89959 122880 41630747931 10000000000 40149225485142071377330508808)
    (Row.mk 89959 122880 44989 61440 41630747931 10000000000 20076453184470301139126109044)
    (Row.mk 44989 61440 29999 40960 41630747931 10000000000 13385529073748207276983244804)
    (Row.mk 29999 40960 2813 3840 8330805971 2000000000 1255008376314462182391822807)
    (Row.mk 2813 3840 18007 24576 8330805971 2000000000 8032789766280752569513015862)
    (Row.mk 18007 24576 15009 20480 8330805971 2000000000 6694604931546032361594190608) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
end
