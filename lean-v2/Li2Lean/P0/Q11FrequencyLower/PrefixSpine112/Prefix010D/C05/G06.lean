/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36783 20480 220717 122880 61635508801 10000000000 65022148105257101583904640401)
    (Row.mk 220717 122880 3449 1920 61635508801 10000000000 1016026892440010930423141975)
    (Row.mk 3449 1920 14717 8192 61635508801 10000000000 4335286274643264710033276265)
    (Row.mk 14717 8192 110387 61440 6164012003 1000000000 32516433557861568560887969821)
    (Row.mk 110387 61440 220793 122880 6164012003 1000000000 65036440104384420917403937467)
    (Row.mk 220793 122880 18401 10240 6164012003 1000000000 5420001090469503643568900283) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
end
