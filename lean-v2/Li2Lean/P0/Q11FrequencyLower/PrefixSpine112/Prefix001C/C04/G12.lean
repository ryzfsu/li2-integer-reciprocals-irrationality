/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1423 2048 85399 122880 397200331 100000000 39264881878527087973264540532)
    (Row.mk 85399 122880 42709 61440 397200331 100000000 19634285289627682803539353892)
    (Row.mk 42709 61440 28479 40960 397200331 100000000 13090753082104355520014213968)
    (Row.mk 28479 40960 5341 7680 794890393 200000000 2454746742481854844974142621)
    (Row.mk 5341 7680 17095 24576 794890393 200000000 7855927295890936304623733865)
    (Row.mk 17095 24576 14249 20480 794890393 200000000 6547220840926259659970474415) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
end
