/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1329 1024 159499 122880 60621419477 10000000000 53463095642365868137253217251)
    (Row.mk 159499 122880 79759 61440 60621419477 10000000000 26733350420293904191418226503)
    (Row.mk 79759 61440 53179 40960 60621419477 10000000000 17823435341823455942931389566)
    (Row.mk 53179 40960 39889 30720 30314444151 5000000000 13368477799254061119667981241)
    (Row.mk 39889 30720 31915 24576 30314444151 5000000000 10695503271045627119699064395)
    (Row.mk 31915 24576 26599 20480 30314444151 5000000000 8913520250018122952837551114) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
end
