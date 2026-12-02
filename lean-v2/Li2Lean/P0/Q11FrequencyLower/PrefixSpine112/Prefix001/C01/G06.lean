/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12767 20480 76621 122880 8937225559 2500000000 37556936686912835597857774966)
    (Row.mk 76621 122880 479 768 8937225559 2500000000 234754012638205380073339786)
    (Row.mk 479 768 25553 40960 8937225559 2500000000 12521449106279053668852270151)
    (Row.mk 25553 40960 38339 61440 35776074749 10000000000 18784026288548560320387863487)
    (Row.mk 38339 61440 76697 122880 35776074749 10000000000 37571757796904119563825882141)
    (Row.mk 76697 122880 6393 10240 35776074749 10000000000 3131288581522461084876258704) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
end
