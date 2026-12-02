/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9167 10240 110023 122880 12248981507 2500000000 44020237790399872254317885302)
    (Row.mk 110023 122880 55021 61440 12248981507 2500000000 22011944837724106921222640534)
    (Row.mk 55021 61440 36687 40960 12248981507 2500000000 14675847178866936396556315912)
    (Row.mk 36687 40960 43 48 49014618151 10000000000 17199684911665470271683510)
    (Row.mk 43 48 110099 122880 49014618151 10000000000 44034845187242541548310979545)
    (Row.mk 110099 122880 18353 20480 49014618151 10000000000 7339749496123927287684018100) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
end
