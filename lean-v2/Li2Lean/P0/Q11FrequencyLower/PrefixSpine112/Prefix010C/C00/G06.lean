/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 7159 4096 214789 122880 30590032019 5000000000 63907000270276973696352234786)
    (Row.mk 214789 122880 26851 15360 30590032019 5000000000 7988821956982288688979103327)
    (Row.mk 26851 15360 71609 40960 30590032019 5000000000 21304717011209782216311487319)
    (Row.mk 71609 40960 107423 61440 1223683781 200000000 31958863201795697883027160335)
    (Row.mk 107423 61440 42973 24576 1223683781 200000000 12784260353149153445097232692)
    (Row.mk 42973 24576 17907 10240 1223683781 200000000 5327073093341147591125394919) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
end
