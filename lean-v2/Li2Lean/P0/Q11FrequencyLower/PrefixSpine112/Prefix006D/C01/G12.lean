/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2677 2048 160639 122880 60767505517 10000000000 53679384016945697327042140070)
    (Row.mk 160639 122880 80329 61440 60767505517 10000000000 26841494209777570925348248136)
    (Row.mk 80329 61440 53559 40960 60767505517 10000000000 17895530936328596353891742557)
    (Row.mk 53559 40960 20087 15360 60774626077 10000000000 6711274648155036645071463350)
    (Row.mk 20087 15360 32143 24576 60774626077 10000000000 10738760309664261525117908672)
    (Row.mk 32143 24576 26789 20480 60774626077 10000000000 8949567649705247535465257073) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
end
