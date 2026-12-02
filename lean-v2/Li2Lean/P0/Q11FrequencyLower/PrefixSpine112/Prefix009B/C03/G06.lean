/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32983 20480 197917 122880 30155795161 5000000000 60728813409737996064383332337)
    (Row.mk 197917 122880 12371 7680 30155795161 5000000000 3795774767826361747363463511)
    (Row.mk 12371 7680 13197 8192 30155795161 5000000000 4049065276773589108731696422)
    (Row.mk 13197 8192 98987 61440 1507819883 250000000 30369781004442876373631267824)
    (Row.mk 98987 61440 197993 122880 1507819883 250000000 60743144857069146585973607950)
    (Row.mk 197993 122880 16501 10240 1507819883 250000000 5062227308012969003534923527) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
end
