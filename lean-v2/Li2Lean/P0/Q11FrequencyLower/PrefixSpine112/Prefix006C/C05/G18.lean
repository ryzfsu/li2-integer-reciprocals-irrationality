/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5297 4096 158929 122880 60545793021 10000000000 53354933479483240825617724916)
    (Row.mk 158929 122880 39737 30720 60545793021 10000000000 13339634769786211321198355105)
    (Row.mk 39737 30720 52989 40960 60545793021 10000000000 17787381555128594873487517211)
    (Row.mk 52989 40960 79493 61440 30276716023 5000000000 26682875119104389540511064175)
    (Row.mk 79493 61440 31801 24576 30276716023 5000000000 10673871159523309633927957656)
    (Row.mk 31801 24576 3313 2560 30276716023 5000000000 1111936694658579388427340633) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
end
