/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6393 10240 15347 24576 35803227501 10000000000 7515833624240946328682335709)
    (Row.mk 15347 24576 38377 61440 35803227501 10000000000 18791436612860540737615111215)
    (Row.mk 38377 61440 25591 40960 35803227501 10000000000 12528859430609981317072016178)
    (Row.mk 25591 40960 9599 15360 8957590133 2500000000 4698785414942834488941001232)
    (Row.mk 9599 15360 76811 122880 8957590133 2500000000 37593988308870629601619832247)
    (Row.mk 76811 122880 2561 4096 8957590133 2500000000 1253256441994171755820664467) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
end
