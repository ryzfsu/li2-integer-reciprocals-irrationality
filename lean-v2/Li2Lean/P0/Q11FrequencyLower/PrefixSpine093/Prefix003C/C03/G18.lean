/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19037 20480 114241 122880 25173331059 5000000000 44830380585922547908063436850)
    (Row.mk 114241 122880 5713 6144 25173331059 5000000000 2241701365421606541111722975)
    (Row.mk 5713 6144 38093 40960 25173331059 5000000000 14945891336106022938846334326)
    (Row.mk 38093 40960 57149 61440 50364466627 10000000000 22420660342792940731844758327)
    (Row.mk 57149 61440 114317 122880 50364466627 10000000000 44844967340241086506819910365)
    (Row.mk 114317 122880 1191 1280 50364466627 10000000000 467173062211345831877679174) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
end
