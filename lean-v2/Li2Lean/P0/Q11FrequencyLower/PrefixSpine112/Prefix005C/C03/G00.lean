/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5961 5120 143083 122880 57832816409 10000000000 50342910340766438403464835331)
    (Row.mk 143083 122880 71551 61440 57832816409 10000000000 25173264079198821443091733519)
    (Row.mk 71551 61440 47707 40960 57832816409 10000000000 16783381986684169680575223452)
    (Row.mk 47707 40960 7157 6144 11568900939 2000000000 2517688187286724022957325660)
    (Row.mk 7157 6144 143159 122880 11568900939 2000000000 50357381515446999722719295529)
    (Row.mk 143159 122880 23863 20480 11568900939 2000000000 8393499878198918068717894936) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
end
