/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2107 2048 126439 122880 3367931439 625000000 47167151483762162749214913877)
    (Row.mk 126439 122880 63229 61440 3367931439 625000000 23585392371185646782610554034)
    (Row.mk 63229 61440 42159 40960 3367931439 625000000 15724805993851726122906062434)
    (Row.mk 42159 40960 3953 3840 210555367 39062500 1474314100041197032664681447)
    (Row.mk 3953 3840 25303 24576 210555367 39062500 9436336880333032014819585143)
    (Row.mk 25303 24576 21089 20480 210555367 39062500 7864219597100038088107118279) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
end
