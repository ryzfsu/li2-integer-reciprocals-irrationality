/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32907 20480 197461 122880 120605169 20000000 60642821663409547319740872977)
    (Row.mk 197461 122880 4937 3072 120605169 20000000 1516160118945484405488628924)
    (Row.mk 4937 3072 65833 40960 120605169 20000000 20216662614362896815106670101)
    (Row.mk 65833 40960 98759 61440 60303647711 10000000000 30326785459609554956866235331)
    (Row.mk 98759 61440 197537 122880 60303647711 10000000000 60657153986212254154558249154)
    (Row.mk 197537 122880 16463 10240 60303647711 10000000000 5055061420339145192566536117) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
end
