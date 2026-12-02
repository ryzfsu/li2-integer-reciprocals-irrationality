/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17337 10240 208063 122880 60737523411 10000000000 62640813040387895848364482479)
    (Row.mk 208063 122880 104041 61440 60737523411 10000000000 31322195637717825085966045217)
    (Row.mk 104041 61440 69367 40960 60737523411 10000000000 20882656500729959247448944925)
    (Row.mk 69367 40960 5203 3072 60740852989 10000000000 1566288693016299989193179376)
    (Row.mk 5203 3072 208139 122880 60740852989 10000000000 62655125930823436328285270171)
    (Row.mk 208139 122880 34693 20480 60740852989 10000000000 10443117355450934729403747714) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C01
end
