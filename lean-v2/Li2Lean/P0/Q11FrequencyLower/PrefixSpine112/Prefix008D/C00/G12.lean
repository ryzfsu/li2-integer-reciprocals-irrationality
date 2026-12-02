/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15779 10240 189367 122880 60405402443 10000000000 59115570533600603396924933473)
    (Row.mk 189367 122880 94693 61440 60405402443 10000000000 29559578837195289297662158012)
    (Row.mk 94693 61440 12627 8192 60405402443 10000000000 3941516320354212700796998834)
    (Row.mk 12627 8192 11839 7680 30201077417 5000000000 3695395745398139692109267184)
    (Row.mk 11839 7680 189443 122880 30201077417 5000000000 59129919037563507766896678106)
    (Row.mk 189443 122880 31577 20480 30201077417 5000000000 9855584356482467272831748983) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
end
