/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 27 16 207379 122880 60698218099 10000000000 62511991043165264494872463251)
    (Row.mk 207379 122880 103699 61440 60698218099 10000000000 31257784788864573717118841284)
    (Row.mk 103699 61440 69139 40960 60698218099 10000000000 20839716034649376044701538321)
    (Row.mk 69139 40960 51859 30720 1896920221 312500000 15630681655455909867778039650)
    (Row.mk 51859 30720 41491 24576 1896920221 312500000 12505261026271422798106413968)
    (Row.mk 41491 24576 34579 20480 1896920221 312500000 10421647272091663984394282249) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
end
