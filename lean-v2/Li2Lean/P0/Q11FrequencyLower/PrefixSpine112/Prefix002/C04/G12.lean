/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7723 10240 18539 24576 5341514181 1250000000 8135790529975120021828164456)
    (Row.mk 18539 24576 46357 61440 5341514181 1250000000 20341314543034471108386002960)
    (Row.mk 46357 61440 30911 40960 5341514181 1250000000 13562101830660693383234005157)
    (Row.mk 30911 40960 5797 7680 42754710601 10000000000 2543123866726451344045782566)
    (Row.mk 5797 7680 92771 122880 42754710601 10000000000 40693658213000570845108625140)
    (Row.mk 92771 122880 3093 4096 42754710601 10000000000 1356577817604077656731668578) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
end
