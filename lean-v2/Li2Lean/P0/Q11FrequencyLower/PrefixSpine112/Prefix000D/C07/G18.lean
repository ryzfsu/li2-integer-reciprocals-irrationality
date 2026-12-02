/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12653 20480 75937 122880 17710637709 5000000000 37423518898459098773801741694)
    (Row.mk 75937 122880 18989 30720 17710637709 5000000000 9356806406601588288561481068)
    (Row.mk 18989 30720 5065 8192 17710637709 5000000000 2495395487697663475222489117)
    (Row.mk 5065 8192 37997 61440 35448688357 10000000000 18717319482823223841508795840)
    (Row.mk 37997 61440 76013 122880 35448688357 10000000000 37438345576962387109190559386)
    (Row.mk 76013 122880 99 160 35448688357 10000000000 48752672069562907557508745) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C07
end
