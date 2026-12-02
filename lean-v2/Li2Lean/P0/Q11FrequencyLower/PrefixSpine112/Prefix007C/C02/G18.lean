/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28689 20480 172153 122880 61793221483 10000000000 55861330227571025760127790355)
    (Row.mk 172153 122880 43043 30720 61793221483 10000000000 13966231776260291231642087521)
    (Row.mk 43043 30720 57397 40960 61793221483 10000000000 18622841323605722865644486388)
    (Row.mk 57397 40960 17221 12288 308979301 50000000 5587212082490129526267420842)
    (Row.mk 17221 12288 172229 122880 308979301 50000000 55875717667295802826363174824)
    (Row.mk 172229 122880 7177 5120 308979301 50000000 2328304770750122858412027948) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
end
