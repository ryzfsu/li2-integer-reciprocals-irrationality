/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 339 640 65107 122880 5951570157 2000000000 35303974785006409095492971934)
    (Row.mk 65107 122880 32563 61440 5951570157 2000000000 17653852858416227192752829708)
    (Row.mk 32563 61440 4343 8192 5951570157 2000000000 2354095773489170819655476210)
    (Row.mk 4343 8192 16291 30720 5958172821 2000000000 8828791860384103401842882342)
    (Row.mk 16291 30720 65183 122880 5958172821 2000000000 35318898234443682721751710381)
    (Row.mk 65183 122880 10867 20480 5958172821 2000000000 5887104830179006275815637868) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C00
end
