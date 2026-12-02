/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19797 20480 118801 122880 12933379299 2500000000 45704957458826489172040730199)
    (Row.mk 118801 122880 5941 6144 12933379299 2500000000 2285429945295069583614902273)
    (Row.mk 5941 6144 39613 40960 12933379299 2500000000 15237413443875526025154996823)
    (Row.mk 39613 40960 59429 61440 5175037361 1000000000 22857940868003575057202835112)
    (Row.mk 59429 61440 118877 122880 5175037361 1000000000 45719523119048207866741966334)
    (Row.mk 118877 122880 2477 2560 5175037361 1000000000 952565926682392703240342958) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
end
