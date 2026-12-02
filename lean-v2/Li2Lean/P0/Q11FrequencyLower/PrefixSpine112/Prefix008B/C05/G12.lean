/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15361 10240 184351 122880 30553457671 5000000000 58168214541715985070250871710)
    (Row.mk 184351 122880 18437 12288 30553457671 5000000000 5817180435170724611764704072)
    (Row.mk 18437 12288 61463 40960 30553457671 5000000000 19391798050447055775548784122)
    (Row.mk 61463 40960 23051 15360 30541693051 5000000000 7272372992577458240542783105)
    (Row.mk 23051 15360 184427 122880 30541693051 5000000000 58182573719544658659136639853)
    (Row.mk 184427 122880 30741 20480 30541693051 5000000000 9697693914686343633481802950) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C05
end
