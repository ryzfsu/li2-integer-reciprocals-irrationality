/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5411 4096 162349 122880 60973300439 10000000000 54003727780692986824202667978)
    (Row.mk 162349 122880 2537 1920 60973300439 10000000000 843864546996195497202917676)
    (Row.mk 2537 1920 54129 40960 60973300439 10000000000 18003644740625751123680270629)
    (Row.mk 54129 40960 81203 61440 12195975353 2000000000 27007268711528900822421592264)
    (Row.mk 81203 61440 32485 24576 12195975353 2000000000 10803628122260149222495430167)
    (Row.mk 32485 24576 13537 10240 12195975353 2000000000 4501811982217389628655901651) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
end
