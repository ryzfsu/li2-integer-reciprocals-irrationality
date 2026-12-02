/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5367 10240 64423 122880 29357380371 10000000000 35169630265149838709694370549)
    (Row.mk 64423 122880 32221 61440 29357380371 10000000000 17586681437180596363834476328)
    (Row.mk 32221 61440 21487 40960 29357380371 10000000000 11725698478906272760575205970)
    (Row.mk 21487 40960 403 768 7347768677 2500000000 219880174701485177626569290)
    (Row.mk 403 768 64499 122880 7347768677 2500000000 35184560420932529676394811725)
    (Row.mk 64499 122880 10753 20480 7347768677 2500000000 5864715473803070345287135050) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
end
