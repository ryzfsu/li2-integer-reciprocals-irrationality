/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30513 20480 183097 122880 12293614913 2000000000 57931264085714954082622205089)
    (Row.mk 183097 122880 45779 30720 12293614913 2000000000 14483713645888438746024854169)
    (Row.mk 45779 30720 12209 8192 12293614913 2000000000 3862563004727174203353543338)
    (Row.mk 12209 8192 91577 61440 2458303849 400000000 28971017773889238719460026130)
    (Row.mk 91577 61440 183173 122880 2458303849 400000000 57945626014168296818845041579)
    (Row.mk 183173 122880 7633 5120 2458303849 400000000 2414550686253292473764010744) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
end
