/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32413 20480 194497 122880 482198911 80000000 60083745945943143509337398130)
    (Row.mk 194497 122880 48629 30720 482198911 80000000 15021832621590829068338544438)
    (Row.mk 48629 30720 12969 8192 482198911 80000000 4006061001159030207643627553)
    (Row.mk 12969 8192 97277 61440 7534354037 1250000000 30047249769505617881046842461)
    (Row.mk 97277 61440 194573 122880 7534354037 1250000000 60098084051242345538896008725)
    (Row.mk 194573 122880 2027 1280 7534354037 1250000000 626059047438338160028931525) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
end
