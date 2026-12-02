/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2905 2048 174319 122880 30935888089 5000000000 56271299476424846013770771674)
    (Row.mk 174319 122880 87169 61440 30935888089 5000000000 28137447517585081430956838745)
    (Row.mk 87169 61440 58119 40960 30935888089 5000000000 18759496860825021823069709107)
    (Row.mk 58119 40960 21797 15360 12374641351 2000000000 7035260764792718303457152495)
    (Row.mk 21797 15360 34879 24576 12374641351 2000000000 11257136328554479552406341338)
    (Row.mk 34879 24576 29069 20480 12374641351 2000000000 9381546192628201821677600993) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
end
