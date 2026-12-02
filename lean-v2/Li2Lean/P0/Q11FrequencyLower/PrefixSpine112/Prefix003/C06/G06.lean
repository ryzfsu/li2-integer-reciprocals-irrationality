/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18011 20480 21617 24576 48353176947 10000000000 8729523779738815288916894317)
    (Row.mk 21617 24576 13513 15360 48353176947 10000000000 5456409156588899907119834004)
    (Row.mk 13513 15360 36041 40960 48353176947 10000000000 14551642527405133344404251136)
    (Row.mk 36041 40960 54071 61440 302326763 62500000 21829290943606417073477140985)
    (Row.mk 54071 61440 108161 122880 302326763 62500000 43662236167709654869825721703)
    (Row.mk 108161 122880 1803 2048 302326763 62500000 727764840395200222873641817) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
end
