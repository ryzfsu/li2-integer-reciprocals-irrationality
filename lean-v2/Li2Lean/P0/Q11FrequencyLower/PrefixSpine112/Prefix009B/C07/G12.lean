/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16653 10240 39971 24576 3018088473 500000000 12218844020186731030410326716)
    (Row.mk 39971 24576 99937 61440 3018088473 500000000 30548901028135351758483216029)
    (Row.mk 99937 61440 66631 40960 3018088473 500000000 20367128000889445834330968571)
    (Row.mk 66631 40960 24989 15360 30181758511 5000000000 7638120742516016147977859765)
    (Row.mk 24989 15360 199931 122880 30181758511 5000000000 61108547868651650260631355497)
    (Row.mk 199931 122880 6665 4096 30181758511 5000000000 2037070992941349068739599865) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
end
