/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20671 20480 24809 24576 53234848927 10000000000 9341840785983396806941251811)
    (Row.mk 24809 24576 3877 3840 53234848927 10000000000 1459776239765656842971774215)
    (Row.mk 3877 3840 41361 40960 53234848927 10000000000 15572158465027629337044257337)
    (Row.mk 41361 40960 62051 61440 53250616121 10000000000 23360055548833630400816436726)
    (Row.mk 62051 61440 124121 122880 53250616121 10000000000 46723746780258805526299542759)
    (Row.mk 124121 122880 2069 2048 53250616121 10000000000 778789707381036481438574754) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
end
