/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9091 10240 109111 122880 12173801281 2500000000 43844919089643291312015395053)
    (Row.mk 109111 122880 10913 12288 12173801281 2500000000 4384857212871911421408766994)
    (Row.mk 10913 12288 36383 40960 12173801281 2500000000 14617408381203806620994211016)
    (Row.mk 36383 40960 6823 7680 48714091129 10000000000 2740992383395390713893247865)
    (Row.mk 6823 7680 109187 122880 48714091129 10000000000 43859531100869650002315335359)
    (Row.mk 109187 122880 18201 20480 48714091129 10000000000 7310530673874609110158115768) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
end
