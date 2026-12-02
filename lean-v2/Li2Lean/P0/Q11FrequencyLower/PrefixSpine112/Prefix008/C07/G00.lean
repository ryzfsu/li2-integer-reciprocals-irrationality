/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7557 5120 181387 122880 61696519127 10000000000 57608076098171040423586177156)
    (Row.mk 181387 122880 90703 61440 61696519127 10000000000 28805833773849167699532745995)
    (Row.mk 90703 61440 12095 8192 61696519127 10000000000 3841017265770882807417177562)
    (Row.mk 12095 8192 45361 30720 6169090179 1000000000 14404712603691938587796821802)
    (Row.mk 45361 30720 181463 122880 6169090179 1000000000 57622441832313865406894307504)
    (Row.mk 181463 122880 30247 20480 6169090179 1000000000 9604338873200594677265740291) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
end
