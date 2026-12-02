/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2997 5120 71947 122880 1045278819 312500000 36644225964921898842342859910)
    (Row.mk 71947 122880 35983 61440 1045278819 312500000 18323970561491388523473549758)
    (Row.mk 35983 61440 4799 8192 1045278819 312500000 2443443749308072032877436189)
    (Row.mk 4799 8192 18001 30720 33477888903 10000000000 9163842828712351009019580787)
    (Row.mk 18001 30720 72023 122880 33477888903 10000000000 36659086348680337284921267799)
    (Row.mk 72023 122880 12007 20480 33477888903 10000000000 6110466890187744100974319541) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
end
