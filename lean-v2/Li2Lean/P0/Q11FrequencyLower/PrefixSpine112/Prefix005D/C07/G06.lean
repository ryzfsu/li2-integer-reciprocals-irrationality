/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4955 4096 148669 122880 14728809473 2500000000 51405874743831535077452091082)
    (Row.mk 148669 122880 9293 7680 14728809473 2500000000 3213093000539769894144881092)
    (Row.mk 9293 7680 49569 40960 14728809473 2500000000 17137700419478470225782569625)
    (Row.mk 49569 40960 74363 61440 58925611881 10000000000 25708357246615987856474335115)
    (Row.mk 74363 61440 29749 24576 58925611881 10000000000 10284065542605835206642020354)
    (Row.mk 29749 24576 12397 10240 58925611881 10000000000 4285328409819181113019060484) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
end
