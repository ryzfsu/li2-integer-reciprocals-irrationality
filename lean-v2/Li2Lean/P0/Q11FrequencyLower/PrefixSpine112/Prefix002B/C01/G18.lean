/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3169 4096 95089 122880 10917323733 2500000000 41141947795183851225340903303)
    (Row.mk 95089 122880 23777 30720 10917323733 2500000000 10286405119933248875503534583)
    (Row.mk 23777 30720 31709 40960 10917323733 2500000000 13716431045004220421827117571)
    (Row.mk 31709 40960 47573 61440 21845657261 5000000000 20576482880515342445885430616)
    (Row.mk 47573 61440 19033 24576 21845657261 5000000000 8231327671558979979472008584)
    (Row.mk 19033 24576 1983 2560 21845657261 5000000000 857506477610690352927224469) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
end
