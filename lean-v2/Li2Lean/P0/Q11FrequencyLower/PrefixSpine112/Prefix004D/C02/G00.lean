/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2743 2560 131683 122880 27621035639 5000000000 48169208901621036210807736283)
    (Row.mk 131683 122880 65851 61440 27621035639 5000000000 24086418482216023589555298802)
    (Row.mk 65851 61440 43907 40960 27621035639 5000000000 16058821669668325414822680749)
    (Row.mk 43907 40960 6587 6144 5525624581 1000000000 2409004651767197174224133256)
    (Row.mk 6587 6144 131759 122880 5525624581 1000000000 48183721043453067715157058345)
    (Row.mk 131759 122880 21963 20480 5525624581 1000000000 8031224838889411081897387402) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
end
