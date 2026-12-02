/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13869 20480 83233 122880 38777752339 10000000000 38844146852999481556902210568)
    (Row.mk 83233 122880 20813 30720 38777752339 10000000000 9711959863824342473596414186)
    (Row.mk 20813 30720 27757 40960 38777752339 10000000000 12950510674272936737026071157)
    (Row.mk 27757 40960 8329 12288 606294501 156250000 3885522455557371734216161890)
    (Row.mk 8329 12288 83309 122880 606294501 156250000 38858917053572002260892188472)
    (Row.mk 83309 122880 217 320 606294501 156250000 101204712283394718959698362) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
end
