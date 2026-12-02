/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6963 10240 16715 24576 38928081163 10000000000 7782121676328725784932538231)
    (Row.mk 16715 24576 41797 61440 38928081163 10000000000 19457150179739638607501527879)
    (Row.mk 41797 61440 27871 40960 38928081163 10000000000 12972664100905451736369808858)
    (Row.mk 27871 40960 5227 7680 7790615767 2000000000 2432605263210294282551532574)
    (Row.mk 5227 7680 83651 122880 7790615767 2000000000 38925376085434178936507205319)
    (Row.mk 83651 122880 2789 4096 7790615767 2000000000 1297635597497820147231161904) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
end
