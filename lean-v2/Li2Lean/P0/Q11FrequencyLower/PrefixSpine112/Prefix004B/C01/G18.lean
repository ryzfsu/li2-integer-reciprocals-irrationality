/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20709 20480 124273 122880 333111543 62500000 46752831521809046880880391177)
    (Row.mk 124273 122880 31073 30720 333111543 62500000 11689116756168740834995792378)
    (Row.mk 31073 30720 41437 40960 333111543 62500000 15586700835864884103244070116)
    (Row.mk 41437 40960 12433 12288 53313566857 10000000000 4676373797057276573878453150)
    (Row.mk 12433 12288 124349 122880 53313566857 10000000000 46767373413613954103806566100)
    (Row.mk 124349 122880 2591 2560 53313566857 10000000000 974396017431726383543043124) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
end
