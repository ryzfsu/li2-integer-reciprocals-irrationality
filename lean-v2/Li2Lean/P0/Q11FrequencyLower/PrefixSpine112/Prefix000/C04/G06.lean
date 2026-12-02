/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10563 20480 63397 122880 14369488271 5000000000 34967999373969811123606758752)
    (Row.mk 63397 122880 7927 15360 14369488271 5000000000 4371466816951304544601783409)
    (Row.mk 7927 15360 4229 8192 14369488271 5000000000 2331697976638816739827111487)
    (Row.mk 4229 8192 31727 61440 14387000863 5000000000 17489602357950262856576393208)
    (Row.mk 31727 61440 63473 122880 14387000863 5000000000 34982939734580523855479618621)
    (Row.mk 63473 122880 5291 10240 14387000863 5000000000 2915556225469791871938776337) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
end
