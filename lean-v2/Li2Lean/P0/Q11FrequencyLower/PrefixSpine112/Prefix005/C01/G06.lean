/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4499 4096 134989 122880 56044228511 10000000000 48800220838746778350472917143)
    (Row.mk 134989 122880 4219 3840 56044228511 10000000000 1525120180908499048270390175)
    (Row.mk 4219 3840 45009 40960 56044228511 10000000000 16269156907285799621812575822)
    (Row.mk 45009 40960 67523 61440 7007212577 1250000000 24405547818553487029515312282)
    (Row.mk 67523 61440 27013 24576 7007212577 1250000000 9762944106964920338399230464)
    (Row.mk 27013 24576 11257 10240 7007212577 1250000000 4068195451251182262642855791) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
end
