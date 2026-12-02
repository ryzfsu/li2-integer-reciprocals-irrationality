/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6621 10240 79471 122880 3708405571 1000000000 38112313184953449593530545589)
    (Row.mk 79471 122880 7949 12288 3708405571 1000000000 3811601287352261255823761647)
    (Row.mk 7949 12288 26503 40960 3708405571 1000000000 12706570841757833476212440476)
    (Row.mk 26503 40960 9941 15360 1484411397 400000000 4765426517527104024060065260)
    (Row.mk 9941 15360 79547 122880 1484411397 400000000 38127111718363322570483954927)
    (Row.mk 79547 122880 13261 20480 1484411397 400000000 6355135209953947003083945818) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
end
