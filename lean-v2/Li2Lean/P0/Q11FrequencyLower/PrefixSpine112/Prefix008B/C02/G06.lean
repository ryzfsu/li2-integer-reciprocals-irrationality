/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6095 4096 182869 122880 61507548519 10000000000 57888177293113640837355044334)
    (Row.mk 182869 122880 22861 15360 61507548519 10000000000 7236470989615496024203642801)
    (Row.mk 22861 15360 60969 40960 61507548519 10000000000 19298452843408641546717294974)
    (Row.mk 60969 40960 91463 61440 15374506221 2500000000 28949474566510732606109247087)
    (Row.mk 91463 61440 36589 24576 15374506221 2500000000 11580507945062508890893681109)
    (Row.mk 36589 24576 15247 10240 15374506221 2500000000 4825510858925093035086744556) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
end
