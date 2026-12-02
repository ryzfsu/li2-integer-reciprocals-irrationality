/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21431 20480 25721 24576 2722943211 500000000 9516243783413111300685800301)
    (Row.mk 25721 24576 8039 7680 2722943211 500000000 2974053124360539683054186600)
    (Row.mk 8039 7680 42881 40960 2722943211 500000000 15862827014516386964921871772)
    (Row.mk 42881 40960 64331 61440 3404605267 625000000 23796056039205732752877045642)
    (Row.mk 64331 61440 128681 122880 3404605267 625000000 47595743094359878522235752025)
    (Row.mk 128681 122880 2145 2048 3404605267 625000000 793322901523312139348633167) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
end
