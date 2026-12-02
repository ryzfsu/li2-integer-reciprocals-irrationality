/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22077 20480 132481 122880 6929927471 1250000000 48321571883852674482054321501)
    (Row.mk 132481 122880 6625 6144 6929927471 1250000000 2416259959209860194035427202)
    (Row.mk 6625 6144 44173 40960 6929927471 1250000000 16109608822158538001110098742)
    (Row.mk 44173 40960 66269 61440 55453425731 10000000000 24166226865345986180001113927)
    (Row.mk 66269 61440 132557 122880 55453425731 10000000000 48336080976850345219610061534)
    (Row.mk 132557 122880 1381 1280 55453425731 10000000000 503538627134945808440869402) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
end
