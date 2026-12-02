/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5329 10240 63967 122880 29085482269 10000000000 35080033549070174584531885712)
    (Row.mk 63967 122880 31993 61440 29085482269 10000000000 17541883643630965121324391623)
    (Row.mk 31993 61440 4267 8192 29085482269 10000000000 2339166731882672010668540992)
    (Row.mk 4267 8192 8003 15360 29119708459 10000000000 4386404327752461856685503971)
    (Row.mk 8003 15360 64043 122880 29119708459 10000000000 35094968218615838236140605812)
    (Row.mk 64043 122880 10677 20480 29119708459 10000000000 5849783628007261270191120551) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
end
