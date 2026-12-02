/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12853 10240 30851 24576 14965995491 2500000000 10493508255808284554136474174)
    (Row.mk 30851 24576 77137 61440 14965995491 2500000000 26235575132371723592910439747)
    (Row.mk 77137 61440 51431 40960 14965995491 2500000000 17491586412110772576493338043)
    (Row.mk 51431 40960 19289 15360 7484116721 1250000000 6559796024226368264254263147)
    (Row.mk 19289 15360 154331 122880 7484116721 1250000000 52481977137182243239571706078)
    (Row.mk 154331 122880 5145 4096 7484116721 1250000000 1749519535548303973139422859) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
end
