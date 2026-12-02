/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 681 640 130771 122880 27506822963 5000000000 47995040357638116837997196441)
    (Row.mk 130771 122880 13079 12288 27506822963 5000000000 4799866930074712095421319894)
    (Row.mk 13079 12288 43603 40960 27506822963 5000000000 16000766075139595376173597883)
    (Row.mk 43603 40960 32707 30720 13757003111 2500000000 12001481782914323394187712456)
    (Row.mk 32707 30720 130847 122880 13757003111 2500000000 48009556019466823229313915371)
    (Row.mk 130847 122880 21811 20480 13757003111 2500000000 8002197481475258955283672034) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
end
