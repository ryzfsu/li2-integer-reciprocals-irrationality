/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 185 256 88819 122880 41162045863 10000000000 39928314492813771756505544368)
    (Row.mk 88819 122880 44419 61440 41162045863 10000000000 19965998641127107236949269443)
    (Row.mk 44419 61440 29619 40960 41162045863 10000000000 13311893346558184496450620544)
    (Row.mk 29619 40960 22219 30720 20592810193 5000000000 9984840691270911600240012662)
    (Row.mk 22219 30720 17779 24576 20592810193 5000000000 7988609091698069492635686301)
    (Row.mk 17779 24576 14819 20480 20592810193 5000000000 6657788019983917931405887785) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
end
