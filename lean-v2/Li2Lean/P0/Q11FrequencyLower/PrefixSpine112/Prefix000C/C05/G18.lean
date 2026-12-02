/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11893 20480 71377 122880 33157889851 10000000000 36532751898912365753649014779)
    (Row.mk 71377 122880 17849 30720 33157889851 10000000000 9134117076383307231017384270)
    (Row.mk 17849 30720 4761 8192 33157889851 10000000000 2436012311356747892734984951)
    (Row.mk 4761 8192 35717 61440 33187106097 10000000000 18271950496689543848410664080)
    (Row.mk 35717 61440 71453 122880 33187106097 10000000000 36547617274629585053036880073)
    (Row.mk 71453 122880 1489 2560 33187106097 10000000000 761486114877405277986998063) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
end
