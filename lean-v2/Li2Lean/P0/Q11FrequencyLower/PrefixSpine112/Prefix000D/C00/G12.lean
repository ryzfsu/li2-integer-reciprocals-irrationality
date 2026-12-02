/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6051 10240 72631 122880 33794924001 10000000000 36777945648510725931826149515)
    (Row.mk 72631 122880 7265 12288 33794924001 10000000000 3678165932325638028915462075)
    (Row.mk 7265 12288 24223 40960 33794924001 10000000000 12261790985676529886335477809)
    (Row.mk 24223 40960 4543 7680 16911801029 5000000000 2299317909365172612263392998)
    (Row.mk 4543 7680 72707 122880 16911801029 5000000000 36792800101708299309397856105)
    (Row.mk 72707 122880 12121 20480 16911801029 5000000000 6132752268773099943949776782) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
end
