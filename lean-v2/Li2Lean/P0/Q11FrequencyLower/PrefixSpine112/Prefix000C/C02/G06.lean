/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11627 20480 69781 122880 258633121 80000000 36220423189324598490809184243)
    (Row.mk 69781 122880 1745 3072 258633121 80000000 905603578836724413334997798)
    (Row.mk 1745 3072 23273 40960 258633121 80000000 12075954358239952041535453427)
    (Row.mk 23273 40960 34919 61440 16179553787 5000000000 18115791476545224489179739607)
    (Row.mk 34919 61440 69857 122880 16179553787 5000000000 36235302788593961231124316674)
    (Row.mk 69857 122880 5823 10240 16179553787 5000000000 3019918548436966120409904011) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
end
