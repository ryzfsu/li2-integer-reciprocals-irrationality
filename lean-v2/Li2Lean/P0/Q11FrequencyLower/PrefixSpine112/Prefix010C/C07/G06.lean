/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36327 20480 217981 122880 61419051981 10000000000 64507556493032462637097641028)
    (Row.mk 217981 122880 2725 1536 61419051981 10000000000 806389132308029607854469218)
    (Row.mk 2725 1536 72673 40960 61419051981 10000000000 21504901556219359136916377441)
    (Row.mk 72673 40960 109019 61440 61423458823 10000000000 32259139372540425529558109934)
    (Row.mk 109019 61440 218057 122880 61423458823 10000000000 64521852813911951365979875157)
    (Row.mk 218057 122880 18173 10240 61423458823 10000000000 5377118906262719986801510695) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
end
