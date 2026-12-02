/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14971 20480 17969 24576 162438049 39062500 8025427904096157816887751358)
    (Row.mk 17969 24576 11233 15360 162438049 39062500 5016352574178553251783407992)
    (Row.mk 11233 15360 29961 40960 162438049 39062500 13378167211609841493993610169)
    (Row.mk 29961 40960 44951 61440 20803725749 5000000000 20069091322346381906418515353)
    (Row.mk 44951 61440 89921 122880 20803725749 5000000000 40141863623026820074168347055)
    (Row.mk 89921 122880 1499 2048 20803725749 5000000000 669092409497339434615732354) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
end
