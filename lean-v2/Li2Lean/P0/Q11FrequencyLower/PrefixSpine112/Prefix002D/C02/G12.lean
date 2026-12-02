/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8559 10240 102727 122880 23251116783 5000000000 42616089094738001704617741347)
    (Row.mk 102727 122880 51373 61440 23251116783 5000000000 21309875307605436781617245402)
    (Row.mk 51373 61440 6851 8192 23251116783 5000000000 2841560807289836328496954068)
    (Row.mk 6851 8192 803 960 46522504341 10000000000 333024012321521893111738106)
    (Row.mk 803 960 102803 122880 46522504341 10000000000 42630735018639429876489112668)
    (Row.mk 102803 122880 17137 20480 46522504341 10000000000 7105732738968034893912198416) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C02
end
