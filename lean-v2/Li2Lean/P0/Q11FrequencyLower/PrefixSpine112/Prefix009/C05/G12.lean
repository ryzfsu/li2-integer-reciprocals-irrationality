/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16273 10240 39059 24576 30138296613 5000000000 12046857714228483991010841248)
    (Row.mk 39059 24576 97657 61440 30138296613 5000000000 30118936359144204826970683006)
    (Row.mk 97657 61440 65111 40960 30138296613 5000000000 20080485618702216068995609792)
    (Row.mk 65111 40960 24419 15360 2411075621 400000000 7530630123074850051551174740)
    (Row.mk 24419 15360 195371 122880 2411075621 400000000 60248625103766530667948001854)
    (Row.mk 195371 122880 6513 4096 2411075621 400000000 2008406973787050099032779651) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
end
