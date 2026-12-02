/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15019 10240 180247 122880 30894317763 5000000000 57392569538656804867710674074)
    (Row.mk 180247 122880 90133 61440 30894317763 5000000000 28698080815797576064960797207)
    (Row.mk 90133 61440 12019 8192 30894317763 5000000000 3826650247583370473400392386)
    (Row.mk 12019 8192 11269 7680 30892426389 5000000000 3587709111570315252938053786)
    (Row.mk 11269 7680 180323 122880 30892426389 5000000000 57406937845720636721251031749)
    (Row.mk 180323 122880 30057 20480 30892426389 5000000000 9568421649256559727415385662) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
end
