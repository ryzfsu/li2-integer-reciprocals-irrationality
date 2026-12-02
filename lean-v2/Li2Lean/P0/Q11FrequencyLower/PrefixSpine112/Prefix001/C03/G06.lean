/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12919 20480 77533 122880 18090656607 5000000000 37734749571909067424462493015)
    (Row.mk 77533 122880 4847 7680 18090656607 5000000000 2358653317064794097911111077)
    (Row.mk 4847 7680 25857 40960 18090656607 5000000000 12580718845409971583508958818)
    (Row.mk 25857 40960 7759 12288 9052043563 2500000000 3774585996149986087065253136)
    (Row.mk 7759 12288 77609 122880 9052043563 2500000000 37749563348857705325256345005)
    (Row.mk 77609 122880 6469 10240 9052043563 2500000000 3146105558192883751576340803) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
end
