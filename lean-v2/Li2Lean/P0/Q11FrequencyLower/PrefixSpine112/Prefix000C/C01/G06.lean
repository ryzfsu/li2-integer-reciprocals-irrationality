/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11551 20480 13865 24576 641767269 200000000 7226226229472270331913558559)
    (Row.mk 13865 24576 2167 3840 641767269 200000000 1129214129528992540761960023)
    (Row.mk 2167 3840 23121 40960 641767269 200000000 12046191033093970079793350843)
    (Row.mk 23121 40960 34691 61440 256948501 80000000 18071147005218572474282507858)
    (Row.mk 34691 61440 69401 122880 256948501 80000000 36146014878406806265419055000)
    (Row.mk 69401 122880 1157 2048 256948501 80000000 602495595053403822932788119) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C01
end
