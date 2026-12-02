/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 697 1280 66931 122880 30791164363 10000000000 35661935093426720297627134292)
    (Row.mk 66931 122880 6695 12288 30791164363 10000000000 3566566164448651745273792372)
    (Row.mk 6695 12288 22323 40960 30791164363 10000000000 11889796050202038977755767768)
    (Row.mk 22323 40960 16747 30720 30822762699 10000000000 8918278652949900612051259464)
    (Row.mk 16747 30720 67007 122880 30822762699 10000000000 35676841028081051652588058438)
    (Row.mk 67007 122880 11171 20480 30822762699 10000000000 5946761233244089358473174776) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
end
