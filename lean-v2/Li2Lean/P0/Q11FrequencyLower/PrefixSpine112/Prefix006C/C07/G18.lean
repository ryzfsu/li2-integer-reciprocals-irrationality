/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26637 20480 159841 122880 60665974527 10000000000 53527987171634846482626487331)
    (Row.mk 159841 122880 7993 6144 60665974527 10000000000 2676579606508006292072733889)
    (Row.mk 7993 6144 53293 40960 60665974527 10000000000 17845065691798158610642040415)
    (Row.mk 53293 40960 79949 61440 30336670007 5000000000 26769401003670290610600825114)
    (Row.mk 79949 61440 159917 122880 30336670007 5000000000 53542406926001126043501283277)
    (Row.mk 159917 122880 833 640 30336670007 5000000000 278885478288431216668529206) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
end
