/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34579 20480 207493 122880 15176171149 2500000000 62533462125403681101440658826)
    (Row.mk 207493 122880 25939 15360 15176171149 2500000000 7817130076239954640938442673)
    (Row.mk 25939 15360 69177 40960 15176171149 2500000000 20846873028699761068445496903)
    (Row.mk 69177 40960 20755 12288 30353965317 5000000000 6254419755394405022481382375)
    (Row.mk 20755 12288 207569 122880 30353965317 5000000000 62547776013455368745038584303)
    (Row.mk 207569 122880 17299 10240 30353965317 5000000000 5212612872052889082868255680) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
end
