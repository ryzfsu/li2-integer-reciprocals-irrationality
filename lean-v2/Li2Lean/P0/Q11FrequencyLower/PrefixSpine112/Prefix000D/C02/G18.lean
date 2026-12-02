/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12273 20480 73657 122880 17153790389 5000000000 36978425759350343267681632232)
    (Row.mk 73657 122880 18419 30720 17153790389 5000000000 9245534309803169525629858285)
    (Row.mk 18419 30720 4913 8192 17153790389 5000000000 2465723245251019317084523750)
    (Row.mk 4913 8192 36857 61440 34335845213 10000000000 18494780039010155979032274551)
    (Row.mk 36857 61440 73733 122880 34335845213 10000000000 36993271436989873435999369846)
    (Row.mk 73733 122880 3073 5120 34335845213 10000000000 1541540948153587413323121136) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
end
