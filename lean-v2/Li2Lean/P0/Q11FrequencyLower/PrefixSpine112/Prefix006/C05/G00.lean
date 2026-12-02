/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6303 5120 151291 122880 29688942547 5000000000 51904364780854093366362827099)
    (Row.mk 151291 122880 15131 12288 29688942547 5000000000 5190797600439630281240762441)
    (Row.mk 15131 12288 50443 40960 29688942547 5000000000 17303862404453665209720806163)
    (Row.mk 50443 40960 37837 30720 59387607759 10000000000 12978799601937803460622382830)
    (Row.mk 37837 30720 151367 122880 59387607759 10000000000 51918809587569998619627562966)
    (Row.mk 151367 122880 25231 20480 59387607759 10000000000 8653736792136731711583085447) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
end
