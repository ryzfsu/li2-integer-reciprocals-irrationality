/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20519 20480 123133 122880 52980969813 10000000000 46534664671439705242028442016)
    (Row.mk 123133 122880 7697 7680 52980969813 10000000000 2908643836228022662041665200)
    (Row.mk 7697 7680 41057 40960 52980969813 10000000000 15513979355876319743917624291)
    (Row.mk 41057 40960 12319 12288 26498462859 5000000000 4654557473538623652164082587)
    (Row.mk 12319 12288 123209 122880 26498462859 5000000000 46549211382924934316641933117)
    (Row.mk 123209 122880 10269 10240 26498462859 5000000000 3879404000854149246969582044) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
end
