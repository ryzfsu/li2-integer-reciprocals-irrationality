/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16311 10240 195751 122880 1883737231 312500000 60320305531552157738046910668)
    (Row.mk 195751 122880 19577 12288 1883737231 312500000 6032388945529079496503397983)
    (Row.mk 19577 12288 65263 40960 1883737231 312500000 20109157789913841972270123793)
    (Row.mk 65263 40960 6119 3840 6028006419 1000000000 1885345539840812681674180929)
    (Row.mk 6119 3840 195827 122880 6028006419 1000000000 60334641170785889477950287070)
    (Row.mk 195827 122880 32641 20480 6028006419 1000000000 10056370842897138555852480424) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
end
