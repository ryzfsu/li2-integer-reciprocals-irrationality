/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11779 20480 70693 122880 8201320797 2500000000 36398933311818176860902474260)
    (Row.mk 70693 122880 8839 15360 8201320797 2500000000 4550331403985194836142503922)
    (Row.mk 8839 15360 23577 40960 8201320797 2500000000 12135456369893121593058723474)
    (Row.mk 23577 40960 7075 12288 32834811083 10000000000 3641008694522454249742764655)
    (Row.mk 7075 12288 70769 122880 32834811083 10000000000 36413804738530033775513455023)
    (Row.mk 70769 122880 5899 10240 32834811083 10000000000 3034793540800731259431594556) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
end
