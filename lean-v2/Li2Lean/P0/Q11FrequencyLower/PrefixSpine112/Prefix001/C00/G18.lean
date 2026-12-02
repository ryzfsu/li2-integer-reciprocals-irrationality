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

theorem g18 : chainSix packedCoefficients
    (Row.mk 12729 20480 76393 122880 35640013737 10000000000 37512469659255736908853641978)
    (Row.mk 76393 122880 19103 30720 35640013737 10000000000 9379043864263532764952682641)
    (Row.mk 19103 30720 25477 40960 35640013737 10000000000 12506627072079942105142642315)
    (Row.mk 25477 40960 7645 12288 35667265713 10000000000 3752358693682426262923553901)
    (Row.mk 7645 12288 76469 122880 35667265713 10000000000 37527292618818875316962213985)
    (Row.mk 76469 122880 3187 5120 35667265713 10000000000 1563791594259795627455923418) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C00
end
