/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16159 10240 193927 122880 60276562119 10000000000 59976205354893248494545572854)
    (Row.mk 193927 122880 96973 61440 60276562119 10000000000 29989895089019259930241453281)
    (Row.mk 96973 61440 12931 8192 60276562119 10000000000 3998891666115674280298734343)
    (Row.mk 12931 8192 3031 1920 60276276643 10000000000 937296246812261335656856262)
    (Row.mk 3031 1920 194003 122880 60276276643 10000000000 59990544590789047239294588560)
    (Row.mk 194003 122880 32337 20480 60276276643 10000000000 9999021562691628768858515742) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
end
