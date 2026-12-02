/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1233 2048 73999 122880 17238416593 5000000000 37045226239370565950435594043)
    (Row.mk 73999 122880 37009 61440 17238416593 5000000000 18524468497755135647044264190)
    (Row.mk 37009 61440 24679 40960 17238416593 5000000000 12350882570519299190086462800)
    (Row.mk 24679 40960 9257 15360 34504964361 10000000000 4632044798440686111479176855)
    (Row.mk 9257 15360 14815 24576 34504964361 10000000000 7412013804685016883583356313)
    (Row.mk 14815 24576 12349 20480 34504964361 10000000000 6177296603211453059407754484) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
end
