/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16349 10240 196207 122880 60283964721 10000000000 60406317141163265432204416226)
    (Row.mk 196207 122880 98113 61440 60283964721 10000000000 30204950421224094711747571668)
    (Row.mk 98113 61440 13083 8192 60283964721 10000000000 4027565635632321529213798482)
    (Row.mk 13083 8192 24533 15360 6028460489 1000000000 7552133527159351461002414521)
    (Row.mk 24533 15360 196283 122880 6028460489 1000000000 60420651890819800989922565460)
    (Row.mk 196283 122880 32717 20480 6028460489 1000000000 10070705925853572627722949588) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
end
