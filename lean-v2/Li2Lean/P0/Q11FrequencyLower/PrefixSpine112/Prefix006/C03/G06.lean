/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25079 20480 150493 122880 59240257483 10000000000 51752680188166836794992349669)
    (Row.mk 150493 122880 9407 7680 59240257483 10000000000 3234768251670194473798827411)
    (Row.mk 9407 7680 50177 40960 59240257483 10000000000 17253301283524441742112353295)
    (Row.mk 50177 40960 15055 12288 29625090561 5000000000 5176351565972055609882781066)
    (Row.mk 15055 12288 150569 122880 29625090561 5000000000 51767127454167881693777171566)
    (Row.mk 150569 122880 12549 10240 29625090561 5000000000 4314228269493198219614774948) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
end
