/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27473 20480 164857 122880 61244557029 10000000000 54479242811816677168256026508)
    (Row.mk 164857 122880 41219 30720 61244557029 10000000000 13620711088141964466164291628)
    (Row.mk 41219 30720 10993 8192 61244557029 10000000000 3632429725380812709929496696)
    (Row.mk 10993 8192 82457 61440 61250278849 10000000000 27245023698126087637911613801)
    (Row.mk 82457 61440 164933 122880 61250278849 10000000000 54493648899190310830422844044)
    (Row.mk 164933 122880 6873 5120 61250278849 10000000000 2270718766230378988687653108) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
end
