/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 567 640 108883 122880 1519360613 312500000 43801080732216552562434197858)
    (Row.mk 108883 122880 54451 61440 1519360613 312500000 21902367030983348937830786205)
    (Row.mk 54451 61440 36307 40960 1519360613 312500000 14602795789153549163950438209)
    (Row.mk 36307 40960 5447 6144 48638474223 10000000000 2190602032435223464177893965)
    (Row.mk 5447 6144 108959 122880 48638474223 10000000000 43815693905704229059347402500)
    (Row.mk 108959 122880 18163 20480 48638474223 10000000000 7303224523077665094115275713) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
end
