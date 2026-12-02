/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 7083 4096 212509 122880 61019779839 10000000000 63477896908082130310519810667)
    (Row.mk 212509 122880 13283 7680 61019779839 10000000000 3967592077531430124066102428)
    (Row.mk 13283 7680 70849 40960 61019779839 10000000000 21161683188317960358394067289)
    (Row.mk 70849 40960 106283 61440 12204733953 2000000000 31744312940718237196603530088)
    (Row.mk 106283 61440 42517 24576 12204733953 2000000000 12698440437990401688999687573)
    (Row.mk 42517 24576 17717 10240 12204733953 2000000000 5291314874208485785838601129) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
end
