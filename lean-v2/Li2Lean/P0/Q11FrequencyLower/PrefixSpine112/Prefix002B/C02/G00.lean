/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1983 2560 95203 122880 43713320573 10000000000 41163983463593223822580105870)
    (Row.mk 95203 122880 47611 61440 43713320573 10000000000 20583827986321492744695088757)
    (Row.mk 47611 61440 31747 40960 43713320573 10000000000 13723776150823414677505793843)
    (Row.mk 31747 40960 4763 6144 21867656533 5000000000 2058750045154140934532038276)
    (Row.mk 4763 6144 95279 122880 21867656533 5000000000 41178673324488525850865680753)
    (Row.mk 95279 122880 15883 20480 21867656533 5000000000 6863724286115863175008445748) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
end
