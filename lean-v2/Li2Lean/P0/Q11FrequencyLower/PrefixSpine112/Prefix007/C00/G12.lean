/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13651 10240 163831 122880 61138138199 10000000000 54284740820525030998061562426)
    (Row.mk 163831 122880 16385 12288 61138138199 10000000000 5428834304577678578484263554)
    (Row.mk 16385 12288 54623 40960 61138138199 10000000000 18097315086095235078815630413)
    (Row.mk 54623 40960 10243 7680 15286054643 2500000000 3393471716128395350318112216)
    (Row.mk 10243 7680 163907 122880 15286054643 2500000000 54299149645085182460998990977)
    (Row.mk 163907 122880 27321 20480 15286054643 2500000000 9050458636563468448774407592) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
end
