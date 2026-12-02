/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27853 20480 167137 122880 7682140721 1250000000 54911338385637932362326510053)
    (Row.mk 167137 122880 41789 30720 7682140721 1250000000 13728734607807353116974568917)
    (Row.mk 41789 30720 11145 8192 7682140721 1250000000 3661235897633953157912064516)
    (Row.mk 11145 8192 83597 61440 960343719 156250000 27461069242740004031974268228)
    (Row.mk 83597 61440 167213 122880 960343719 156250000 54925738494143964909975847988)
    (Row.mk 167213 122880 871 640 960343719 156250000 286090304638039518855493832) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
end
