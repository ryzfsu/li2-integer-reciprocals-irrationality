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

theorem g18 : chainSix packedCoefficients
    (Row.mk 16681 20480 20021 24576 45556038631 10000000000 8422108720686785292730830204)
    (Row.mk 20021 24576 25031 30720 45556038631 10000000000 10528552206118605652263546202)
    (Row.mk 25031 30720 33381 40960 45556038631 10000000000 14039291339406287729847680636)
    (Row.mk 33381 40960 50081 61440 45576896081 10000000000 21060769592337186840320220525)
    (Row.mk 50081 61440 100181 122880 45576896081 10000000000 42125204323848077024972476089)
    (Row.mk 100181 122880 835 1024 45576896081 10000000000 351073911964559113611829532) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C04
end
