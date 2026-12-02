/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29639 20480 177853 122880 30943463669 5000000000 56939878857375749189286432073)
    (Row.mk 177853 122880 11117 7680 30943463669 5000000000 3558967020333614743845880121)
    (Row.mk 11117 7680 59297 40960 30943463669 5000000000 18982355260752587908221006376)
    (Row.mk 59297 40960 17791 12288 30942888839 5000000000 5695065922813762286392154961)
    (Row.mk 17791 12288 177929 122880 30942888839 5000000000 56954252662979502990623254034)
    (Row.mk 177929 122880 14829 10240 30942888839 5000000000 4746487173898791103526622177) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
end
