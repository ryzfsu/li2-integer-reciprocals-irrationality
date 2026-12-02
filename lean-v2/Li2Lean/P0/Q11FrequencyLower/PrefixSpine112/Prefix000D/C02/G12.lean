/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6127 10240 73543 122880 1712549229 500000000 36956156032992027825845801689)
    (Row.mk 73543 122880 36781 61440 1712549229 500000000 18479933877483895225461932347)
    (Row.mk 36781 61440 24527 40960 1712549229 500000000 12321193145520307449999368216)
    (Row.mk 24527 40960 115 192 6855858783 2000000000 57761392309036855178187160)
    (Row.mk 115 192 73619 122880 6855858783 2000000000 36971002678647944117093255221)
    (Row.mk 73619 122880 12273 20480 6855858783 2000000000 6162452373194357753154464111) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
end
