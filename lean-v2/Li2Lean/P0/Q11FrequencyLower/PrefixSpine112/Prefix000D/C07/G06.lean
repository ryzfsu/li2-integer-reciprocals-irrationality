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

theorem g06 : chainSix packedCoefficients
    (Row.mk 2523 4096 75709 122880 35311420017 10000000000 37379035125565580478425800580)
    (Row.mk 75709 122880 4733 7680 35311420017 10000000000 2336421395067466713603358285)
    (Row.mk 4733 7680 25249 40960 35311420017 10000000000 12462149825855235974802523148)
    (Row.mk 25249 40960 37883 61440 35338914499 10000000000 18695078297517955264655321024)
    (Row.mk 37883 61440 15157 24576 35338914499 10000000000 7478772734700335807498841891)
    (Row.mk 15157 24576 6317 10240 35338914499 10000000000 3116464226081217710921718789) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C07
end
