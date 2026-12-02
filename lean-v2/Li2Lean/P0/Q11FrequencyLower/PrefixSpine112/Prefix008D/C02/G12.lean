/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3171 2048 190279 122880 60359495153 10000000000 59287742192110457721813097303)
    (Row.mk 190279 122880 95149 61440 60359495153 10000000000 29645664430642602230491723322)
    (Row.mk 95149 61440 63439 40960 60359495153 10000000000 19764971840226099203872855761)
    (Row.mk 63439 40960 1487 960 30178515019 5000000000 463269548205402438269288781)
    (Row.mk 1487 960 38071 24576 30178515019 5000000000 11860417762025324482409816020)
    (Row.mk 38071 24576 31729 20480 30178515019 5000000000 9884279240030900434795255117) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
end
