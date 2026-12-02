/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1039 1280 99763 122880 45430622911 10000000000 42044564948941262491959137161)
    (Row.mk 99763 122880 49891 61440 45430622911 10000000000 21024115331266054752749083128)
    (Row.mk 49891 61440 33267 40960 45430622911 10000000000 14017298782899402652502403232)
    (Row.mk 33267 40960 4991 6144 45451557833 10000000000 2102778100372336455630710460)
    (Row.mk 4991 6144 99839 122880 45451557833 10000000000 42059227638784841681781581981)
    (Row.mk 99839 122880 16643 20480 45451557833 10000000000 7010482207119951970577610758) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C04
end
