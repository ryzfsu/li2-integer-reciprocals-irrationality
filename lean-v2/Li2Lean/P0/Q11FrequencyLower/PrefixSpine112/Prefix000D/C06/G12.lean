/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6279 10240 75367 122880 35146021003 10000000000 37312298919326003614201095034)
    (Row.mk 75367 122880 37693 61440 35146021003 10000000000 18658003409663993459577718484)
    (Row.mk 37693 61440 5027 8192 35146021003 10000000000 2487980978672837290920355356)
    (Row.mk 5027 8192 2357 3840 7034727837 2000000000 1166356953175981717519851274)
    (Row.mk 2357 3840 75443 122880 7034727837 2000000000 37327130283956242952029917123)
    (Row.mk 75443 122880 12577 20480 7034727837 2000000000 6221806337846454635461018113) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
end
