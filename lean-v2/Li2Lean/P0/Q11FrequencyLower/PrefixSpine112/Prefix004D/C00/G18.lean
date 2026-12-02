/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21849 20480 131113 122880 1721864541 312500000 48060358516095275844834187029)
    (Row.mk 131113 122880 32783 30720 1721864541 312500000 12015996781992714414838246301)
    (Row.mk 32783 30720 43717 40960 1721864541 312500000 16022538573828055385454095575)
    (Row.mk 43717 40960 13117 12288 55113959909 10000000000 4807124429663935949071065498)
    (Row.mk 13117 12288 131189 122880 55113959909 10000000000 48074872853440594540822614712)
    (Row.mk 131189 122880 5467 5120 55113959909 10000000000 2003270891328834454549841387) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
end
