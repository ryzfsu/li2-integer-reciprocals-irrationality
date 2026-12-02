/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14639 10240 175687 122880 1237923233 200000000 56530150594574075135741435933)
    (Row.mk 175687 122880 87853 61440 1237923233 200000000 28266872667590096174149301684)
    (Row.mk 87853 61440 11715 8192 1237923233 200000000 3769156004300154873878389913)
    (Row.mk 11715 8192 1373 960 61896707459 10000000000 441726052988614215915206010)
    (Row.mk 1373 960 175763 122880 61896707459 10000000000 56544529489303233602934899897)
    (Row.mk 175763 122880 29297 20480 61896707459 10000000000 9424687364131052686566350998) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
end
