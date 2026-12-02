/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10953 10240 26291 24576 11037050593 2000000000 9625134144763416736928542182)
    (Row.mk 26291 24576 65737 61440 11037050593 2000000000 24064649502903451717130246852)
    (Row.mk 65737 61440 43831 40960 11037050593 2000000000 16044309089836367255345711622)
    (Row.mk 43831 40960 16439 15360 55199475559 10000000000 6017069439365976741890000380)
    (Row.mk 16439 15360 131531 122880 55199475559 10000000000 48140183742067173929152143869)
    (Row.mk 131531 122880 4385 4096 55199475559 10000000000 1604793731697710482292186339) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
end
