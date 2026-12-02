/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14259 10240 171127 122880 61740825569 10000000000 55667081415553409583011366056)
    (Row.mk 171127 122880 85573 61440 61740825569 10000000000 27835339463938563071620988174)
    (Row.mk 85573 61440 11411 8192 61740825569 10000000000 3711618428558924584597614496)
    (Row.mk 11411 8192 10699 7680 493951797 80000000 3479867119817245502606226374)
    (Row.mk 10699 7680 171203 122880 493951797 80000000 55681471393955593943485226046)
    (Row.mk 171203 122880 28537 20480 493951797 80000000 9280844809837525976178678888) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
end
