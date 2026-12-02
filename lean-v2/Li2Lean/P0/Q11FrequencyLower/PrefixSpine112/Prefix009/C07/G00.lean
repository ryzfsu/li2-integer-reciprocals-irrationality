/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1633 1024 195979 122880 60281610209 10000000000 60363312003777942039003611737)
    (Row.mk 195979 122880 97999 61440 60281610209 10000000000 30183447908085430545209484854)
    (Row.mk 97999 61440 65339 40960 60281610209 10000000000 20123493206431903431927117458)
    (Row.mk 65339 40960 49009 30720 94190887 15625000 15093515853288535028094940053)
    (Row.mk 49009 30720 39211 24576 94190887 15625000 12075529439549560120275209897)
    (Row.mk 39211 24576 32679 20480 94190887 15625000 10063538495513056904654170087) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
end
