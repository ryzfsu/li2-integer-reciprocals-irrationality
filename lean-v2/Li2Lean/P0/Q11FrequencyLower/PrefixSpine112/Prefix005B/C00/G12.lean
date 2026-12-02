/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11523 10240 27659 24576 568052909 100000000 9886140306700964931552637218)
    (Row.mk 27659 24576 69157 61440 568052909 100000000 24717161744862707198126537337)
    (Row.mk 69157 61440 46111 40960 568052909 100000000 16479315143022939260819905705)
    (Row.mk 46111 40960 8647 7680 56818047497 10000000000 3090097959471171495681963777)
    (Row.mk 8647 7680 138371 122880 56818047497 10000000000 49445189257138900852070156381)
    (Row.mk 138371 122880 4613 4096 56818047497 10000000000 1648293704862433181758285149) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
end
