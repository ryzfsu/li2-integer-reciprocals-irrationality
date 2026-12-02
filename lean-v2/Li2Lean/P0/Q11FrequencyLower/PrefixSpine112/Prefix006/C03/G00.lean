/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1253 1024 150379 122880 59220367409 10000000000 51731008847829405667886070388)
    (Row.mk 150379 122880 75199 61440 59220367409 10000000000 25867310387343370928564651929)
    (Row.mk 75199 61440 50139 40960 59220367409 10000000000 17246077562273176127022416109)
    (Row.mk 50139 40960 37609 30720 59230319573 10000000000 12935461146057712210827523363)
    (Row.mk 37609 30720 30091 24576 59230319573 10000000000 10349091293384757194788817517)
    (Row.mk 30091 24576 25079 20480 59230319573 10000000000 8624844722483570271640858430) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
end
