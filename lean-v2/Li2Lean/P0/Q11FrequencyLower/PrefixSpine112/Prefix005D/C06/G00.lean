/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 617 512 148099 122880 29405368169 5000000000 51297469806313704289038819492)
    (Row.mk 148099 122880 74059 61440 29405368169 5000000000 25650541761382370031102100886)
    (Row.mk 74059 61440 49379 40960 29405368169 5000000000 17101565741371586034388720619)
    (Row.mk 49379 40960 37039 30720 29410624333 5000000000 12827077727591737289075258851)
    (Row.mk 37039 30720 29635 24576 29410624333 5000000000 10262384916304900610762534269)
    (Row.mk 29635 24576 24699 20480 29410624333 5000000000 8552589706265101452677165984) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
end
