/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4441 5120 106603 122880 2392607393 500000000 43362503251797959374975456433)
    (Row.mk 106603 122880 53311 61440 2392607393 500000000 21683079768480969341354428747)
    (Row.mk 53311 61440 35547 40960 2392607393 500000000 14456605265708774914086072144)
    (Row.mk 35547 40960 5333 6144 119678929 25000000 2168673601614871986857948814)
    (Row.mk 5333 6144 106679 122880 119678929 25000000 43377128242481603676163004408)
    (Row.mk 106679 122880 17783 20480 119678929 25000000 7230130737947522399031913222) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
end
