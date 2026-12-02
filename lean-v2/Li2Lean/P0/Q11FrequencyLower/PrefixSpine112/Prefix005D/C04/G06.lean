/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24547 20480 147301 122880 58662122429 10000000000 51145680036756607284897305107)
    (Row.mk 147301 122880 3683 3072 58662122429 10000000000 1278732359758594006193196676)
    (Row.mk 3683 3072 49113 40960 58662122429 10000000000 17050969576231685374331848372)
    (Row.mk 49113 40960 73679 61440 58672826631 10000000000 25578261525906862133380496363)
    (Row.mk 73679 61440 147377 122880 58672826631 10000000000 51160137359702993108896139872)
    (Row.mk 147377 122880 12283 10240 58672826631 10000000000 4263645971030507512785078687) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
end
