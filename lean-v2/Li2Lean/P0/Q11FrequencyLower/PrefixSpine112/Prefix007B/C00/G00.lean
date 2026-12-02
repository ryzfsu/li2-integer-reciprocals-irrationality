/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 871 640 167251 122880 61466847969 10000000000 54932938474561295265710443469)
    (Row.mk 167251 122880 16727 12288 61466847969 10000000000 5493653844631950627491678004)
    (Row.mk 16727 12288 55763 40960 61466847969 10000000000 18313379468593546144770928781)
    (Row.mk 55763 40960 41827 30720 61471675577 10000000000 13735934588236777222104528464)
    (Row.mk 41827 30720 167327 122880 61471675577 10000000000 54947338287821334140048795338)
    (Row.mk 167327 122880 27891 20480 61471675577 10000000000 9158489701734288341755474575) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
end
