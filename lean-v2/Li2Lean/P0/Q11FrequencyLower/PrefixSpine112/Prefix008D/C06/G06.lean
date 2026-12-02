/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6399 4096 191989 122880 60303264697 10000000000 59610503449729514503230674456)
    (Row.mk 191989 122880 24001 15360 60303264697 10000000000 7451761155701667330186751766)
    (Row.mk 24001 15360 64009 40960 60303264697 10000000000 19872558343957842981825230474)
    (Row.mk 64009 40960 96023 61440 60301966129 10000000000 29810630404255910895215255964)
    (Row.mk 96023 61440 38413 24576 60301966129 10000000000 11924969315105990625851859620)
    (Row.mk 38413 24576 16007 10240 60301966129 10000000000 4969036027744138207719890185) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
end
