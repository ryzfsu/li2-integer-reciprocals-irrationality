/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12169 10240 146047 122880 58423198961 10000000000 50907098850877294580648420111)
    (Row.mk 146047 122880 73033 61440 58423198961 10000000000 25455357108608915690854067141)
    (Row.mk 73033 61440 9739 8192 58423198961 10000000000 3394288637873820585710059110)
    (Row.mk 9739 8192 18263 15360 913034387 156250000 6364743112943627253634930473)
    (Row.mk 18263 15360 146123 122880 913034387 156250000 50921560223546249399849136827)
    (Row.mk 146123 122880 24357 20480 913034387 156250000 8487529254683715372902435653) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
end
