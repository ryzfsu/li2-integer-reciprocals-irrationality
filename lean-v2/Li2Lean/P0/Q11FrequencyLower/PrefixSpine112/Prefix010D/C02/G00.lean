/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4567 2560 43847 24576 61517039559 10000000000 12948686061456604767525929191)
    (Row.mk 43847 24576 109627 61440 61517039559 10000000000 32373501950185101338206517852)
    (Row.mk 109627 61440 73091 40960 61517039559 10000000000 21583525828648626430052211914)
    (Row.mk 73091 40960 54823 30720 61521543973 10000000000 16188537766002824322517039964)
    (Row.mk 54823 30720 219311 122880 61521543973 10000000000 64757724634567700010233207493)
    (Row.mk 219311 122880 7311 4096 61521543973 10000000000 2158709939920544350256438819) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
end
