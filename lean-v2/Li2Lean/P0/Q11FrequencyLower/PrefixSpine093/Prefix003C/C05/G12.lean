/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1917 2048 115039 122880 50594841991 10000000000 44983523515527318649776043922)
    (Row.mk 115039 122880 57529 61440 50594841991 10000000000 22493584646287624753615573727)
    (Row.mk 57529 61440 38359 40960 50594841991 10000000000 14996938349076597015294784987)
    (Row.mk 38359 40960 14387 15360 50612479903 10000000000 5624307597437048332000733186)
    (Row.mk 14387 15360 23023 24576 50612479903 10000000000 8999621297876095586071478182)
    (Row.mk 23023 24576 19189 20480 50612479903 10000000000 7500292029481250777491222139) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
end
