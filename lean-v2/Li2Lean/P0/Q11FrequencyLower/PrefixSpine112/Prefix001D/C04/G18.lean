/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14857 20480 89161 122880 8260654383 2000000000 39994599810883456577730772406)
    (Row.mk 89161 122880 4459 6144 8260654383 2000000000 1999914101265726084214876772)
    (Row.mk 4459 6144 29733 40960 8260654383 2000000000 13333988069294803196827957462)
    (Row.mk 29733 40960 44609 61440 20663379053 5000000000 20002823179300958977386084628)
    (Row.mk 44609 61440 89237 122880 20663379053 5000000000 40009328477475841120880335992)
    (Row.mk 89237 122880 3719 5120 20663379053 5000000000 1667208773521457088306541286) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
end
