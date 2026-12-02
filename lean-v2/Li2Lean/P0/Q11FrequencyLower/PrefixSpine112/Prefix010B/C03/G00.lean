/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8849 5120 42479 24576 61012018857 10000000000 12691287749223471173300531709)
    (Row.mk 42479 24576 106207 61440 61012018857 10000000000 31730007563192461639125125270)
    (Row.mk 106207 61440 70811 40960 61012018857 10000000000 21154530499558216930459267827)
    (Row.mk 70811 40960 53113 30720 30507948099 5000000000 15866791965746971764683104857)
    (Row.mk 53113 30720 212471 122880 30507948099 5000000000 63470744219325980426185275579)
    (Row.mk 212471 122880 7083 4096 30507948099 5000000000 2115810685589675964423993300) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
end
