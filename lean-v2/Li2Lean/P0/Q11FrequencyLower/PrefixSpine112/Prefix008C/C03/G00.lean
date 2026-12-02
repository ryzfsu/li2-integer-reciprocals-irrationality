/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1557 1024 186859 122880 30307094919 5000000000 58641980623572930608776283007)
    (Row.mk 186859 122880 93439 61440 30307094919 5000000000 29322784541397069766861959614)
    (Row.mk 93439 61440 62299 40960 30307094919 5000000000 19549719177302333246703166558)
    (Row.mk 62299 40960 46729 30720 60607631559 10000000000 14663186492728341638143986325)
    (Row.mk 46729 30720 37387 24576 60607631559 10000000000 11731266879963018967305223840)
    (Row.mk 37387 24576 31159 20480 60607631559 10000000000 9776653803102339833044414819) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
end
