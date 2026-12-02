/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7761 10240 93151 122880 42912500543 10000000000 40767178777759460549783591579)
    (Row.mk 93151 122880 9317 12288 42912500543 10000000000 4077085448948707443619905346)
    (Row.mk 9317 12288 31063 40960 42912500543 10000000000 13591510057043544032508701065)
    (Row.mk 31063 40960 11651 15360 42934986353 10000000000 5097275727837283589819093294)
    (Row.mk 11651 15360 93227 122880 42934986353 10000000000 40781881444198116484632263193)
    (Row.mk 93227 122880 15541 20480 42934986353 10000000000 6797592839273050763849122475) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
end
