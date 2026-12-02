/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33667 20480 202021 122880 60437931533 10000000000 61502505806146780994113088654)
    (Row.mk 202021 122880 5051 3072 60437931533 10000000000 1537652168810686946582569362)
    (Row.mk 5051 3072 67353 40960 60437931533 10000000000 20503222563315201303596997877)
    (Row.mk 67353 40960 101039 61440 60440191483 10000000000 30756624309351344725860175305)
    (Row.mk 101039 61440 202097 122880 60440191483 10000000000 61516829538700264441167879705)
    (Row.mk 202097 122880 16843 10240 60440191483 10000000000 5126700870828321539521001281) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
end
