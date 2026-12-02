/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2363 2560 113443 122880 50096147463 10000000000 44677197737993821796747018340)
    (Row.mk 113443 122880 56731 61440 50096147463 10000000000 22340422707852505980570094661)
    (Row.mk 56731 61440 37827 40960 50096147463 10000000000 14894831023519690921049089433)
    (Row.mk 37827 40960 5675 6144 10022823779 2000000000 2234407035128080065993538425)
    (Row.mk 5675 6144 113519 122880 10022823779 2000000000 44691788311718192886063755587)
    (Row.mk 113519 122880 18923 20480 10022823779 2000000000 7449239316339073475819731758) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
end
