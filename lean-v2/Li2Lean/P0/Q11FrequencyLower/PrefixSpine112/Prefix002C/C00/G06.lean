/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16339 20480 98053 122880 2799783167 625000000 41714537513332025927153370598)
    (Row.mk 98053 122880 12259 15360 2799783167 625000000 5214775715605085300200607095)
    (Row.mk 12259 15360 32697 40960 2799783167 625000000 13907291302756190577589830640)
    (Row.mk 32697 40960 9811 12288 11204464143 2500000000 4172554206362309984514218403)
    (Row.mk 9811 12288 98129 122880 11204464143 2500000000 41729210190911670002513683021)
    (Row.mk 98129 122880 8179 10240 11204464143 2500000000 3477739857511806900765808520) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
end
