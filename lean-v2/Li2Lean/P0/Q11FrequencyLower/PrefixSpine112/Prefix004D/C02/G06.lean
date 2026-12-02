/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21963 20480 131797 122880 6908801041 1250000000 48190977004998256107438357128)
    (Row.mk 131797 122880 16477 15360 6908801041 1250000000 6024325619805318949682986295)
    (Row.mk 16477 15360 8789 8192 6908801041 1250000000 3213215526244897782397754329)
    (Row.mk 8789 8192 65927 61440 55284558813 10000000000 24100930405347557019150631761)
    (Row.mk 65927 61440 131873 122880 55284558813 10000000000 48205488709511604761163963948)
    (Row.mk 131873 122880 10991 10240 55284558813 10000000000 4017426382510587408589863401) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
end
