/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6209 4096 186289 122880 60686328127 10000000000 58534322137333266333374195907)
    (Row.mk 186289 122880 46577 30720 60686328127 10000000000 14634477725167486624673598497)
    (Row.mk 46577 30720 62109 40960 60686328127 10000000000 19513833217947467981578697498)
    (Row.mk 62109 40960 93173 61440 60678530429 10000000000 29272544198426253920209116860)
    (Row.mk 93173 61440 37273 24576 60678530429 10000000000 11709735425940425378216873928)
    (Row.mk 37273 24576 3883 2560 60678530429 10000000000 1219838871924856861221832720) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
end
