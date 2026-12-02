/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 99 160 76051 122880 35476081023 10000000000 37445758683043763274105935289)
    (Row.mk 76051 122880 7607 12288 35476081023 10000000000 3744946517783227113645871058)
    (Row.mk 7607 12288 25363 40960 35476081023 10000000000 12484390544600455040801944311)
    (Row.mk 25363 40960 19027 30720 35503453447 10000000000 9364219512740642269824125412)
    (Row.mk 19027 30720 76127 122880 35503453447 10000000000 37460584429327402173084883522)
    (Row.mk 76127 122880 12691 20480 35503453447 10000000000 6244048461484563148460852793) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C00
end
