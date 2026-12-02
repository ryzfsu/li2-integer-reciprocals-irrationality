/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12691 20480 15233 24576 2220675357 625000000 7493599413942801808560952330)
    (Row.mk 15233 24576 9523 15360 2220675357 625000000 4683962916469849720697087380)
    (Row.mk 9523 15360 25401 40960 2220675357 625000000 12491803185017748507929825960)
    (Row.mk 25401 40960 38111 61440 35558137823 10000000000 18739557869804424056458056485)
    (Row.mk 38111 61440 76241 122880 35558137823 10000000000 37482821885437096661621334095)
    (Row.mk 76241 122880 1271 2048 35558137823 10000000000 624775466542491293903121461) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C00
end
