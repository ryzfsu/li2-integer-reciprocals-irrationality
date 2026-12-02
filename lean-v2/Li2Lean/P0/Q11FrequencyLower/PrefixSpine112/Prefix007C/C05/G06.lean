/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28879 20480 173293 122880 30920138393 5000000000 56077122254159024390378506539)
    (Row.mk 173293 122880 677 480 30920138393 5000000000 219065306382650416163216902)
    (Row.mk 677 480 57777 40960 30920138393 5000000000 18694771534066108990230935096)
    (Row.mk 57777 40960 17335 12288 15460576171 2500000000 5608791075888070918902414632)
    (Row.mk 17335 12288 173369 122880 15460576171 2500000000 56091506904007876115335382381)
    (Row.mk 173369 122880 14449 10240 15460576171 2500000000 4674591919798504174584501689) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
end
