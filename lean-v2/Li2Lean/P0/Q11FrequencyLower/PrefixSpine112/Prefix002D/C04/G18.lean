/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17289 20480 103753 122880 9373036169 2000000000 42813773680753615038971431748)
    (Row.mk 103753 122880 25943 30720 9373036169 2000000000 10704358447181116278794888121)
    (Row.mk 25943 30720 34597 40960 9373036169 2000000000 14273697956907402270130470530)
    (Row.mk 34597 40960 10381 12288 46885225259 10000000000 4282475392675349961691185317)
    (Row.mk 10381 12288 103829 122880 46885225259 10000000000 42828413956825000703364641344)
    (Row.mk 103829 122880 4327 5120 46885225259 10000000000 1784669748372640204821900879) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
end
