/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26181 20480 31421 24576 60292558211 10000000000 10601746601757713794648049120)
    (Row.mk 31421 24576 39281 30720 60292558211 10000000000 13253084977403457449660817279)
    (Row.mk 39281 30720 52381 40960 60292558211 10000000000 17671982265584590709052410011)
    (Row.mk 52381 40960 78581 61440 12060145191 2000000000 26509776835105594484902959281)
    (Row.mk 78581 61440 157181 122880 12060145191 2000000000 53023160529988872567046831730)
    (Row.mk 157181 122880 655 512 12060145191 2000000000 220944864067040059954335194) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
end
