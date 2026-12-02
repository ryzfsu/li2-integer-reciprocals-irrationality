/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17109 10240 205327 122880 60587945917 10000000000 62125459880930265953830902465)
    (Row.mk 205327 122880 102673 61440 60587945917 10000000000 31064519662624801127363219255)
    (Row.mk 102673 61440 13691 8192 60587945917 10000000000 4142174584071154275269009571)
    (Row.mk 13691 8192 25673 15360 15147711241 2500000000 7767024773548108852233671512)
    (Row.mk 25673 15360 205403 122880 15147711241 2500000000 62139777607203741220323035463)
    (Row.mk 205403 122880 34237 20480 15147711241 2500000000 10357226169587565648928685253) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
end
