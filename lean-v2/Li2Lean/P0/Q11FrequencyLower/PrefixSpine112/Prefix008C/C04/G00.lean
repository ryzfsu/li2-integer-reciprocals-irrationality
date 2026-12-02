/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1951 1280 37463 24576 60564623269 10000000000 11745620171745600355140940233)
    (Row.mk 37463 24576 93667 61440 60564623269 10000000000 29365844537929991539487245137)
    (Row.mk 93667 61440 62451 40960 60564623269 10000000000 19578425760976005665016924381)
    (Row.mk 62451 40960 46843 30720 60558868099 10000000000 14684716369983486966588957054)
    (Row.mk 46843 30720 187391 122880 60558868099 10000000000 58742453666879619579504778622)
    (Row.mk 187391 122880 6247 4096 60558868099 10000000000 1958201394792229185514931772) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
end
