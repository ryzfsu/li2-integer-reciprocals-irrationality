/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10041 10240 120511 122880 52234076659 10000000000 46032602785106665506903222975)
    (Row.mk 120511 122880 12053 12288 52234076659 10000000000 4603624233094683156320908239)
    (Row.mk 12053 12288 40183 40960 52234076659 10000000000 15346627285296629198712559717)
    (Row.mk 40183 40960 15071 15360 816415299 156250000 5755440169992598632752716028)
    (Row.mk 15071 15360 120587 122880 816415299 156250000 46047160843104489822062655382)
    (Row.mk 120587 122880 20101 20480 816415299 156250000 7675133384230990357163900675) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
end
