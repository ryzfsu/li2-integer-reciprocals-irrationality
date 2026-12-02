/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7063 5120 169531 122880 61641865987 10000000000 55364847958003946669472209878)
    (Row.mk 169531 122880 16955 12288 61641865987 10000000000 5536844647119264600111797365)
    (Row.mk 16955 12288 56523 40960 61641865987 10000000000 18457348324123267298925765355)
    (Row.mk 56523 40960 42397 30720 61645748097 10000000000 13843910865384439002895011824)
    (Row.mk 42397 30720 169607 122880 61645748097 10000000000 55379241938698849384208484391)
    (Row.mk 169607 122880 28271 20480 61645748097 10000000000 9230473400642570406183765813) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
end
