/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13147 20480 78901 122880 18410382691 5000000000 38001305354039248533989176354)
    (Row.mk 78901 122880 1973 3072 18410382691 5000000000 950125153804056185946631893)
    (Row.mk 1973 3072 26313 40960 18410382691 5000000000 12669568971047802202650414845)
    (Row.mk 26313 40960 39479 61440 18423588271 5000000000 19006203818496787030222473055)
    (Row.mk 39479 61440 78977 122880 18423588271 5000000000 38016108323723593478670793747)
    (Row.mk 78977 122880 6583 10240 18423588271 5000000000 3168317414445358684607864635) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C06
end
