/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31197 20480 187201 122880 6057641531 1000000000 58706571344489878181773266902)
    (Row.mk 187201 122880 9361 6144 6057641531 1000000000 2935507981102215027111186260)
    (Row.mk 9361 6144 62413 40960 6057641531 1000000000 19571249296507899960339242752)
    (Row.mk 62413 40960 93629 61440 60570471719 10000000000 29358668073464961639206545098)
    (Row.mk 93629 61440 187277 122880 60570471719 10000000000 58720924394264817358005170111)
    (Row.mk 187277 122880 1951 1280 60570471719 10000000000 611713673245106544654891219) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
end
