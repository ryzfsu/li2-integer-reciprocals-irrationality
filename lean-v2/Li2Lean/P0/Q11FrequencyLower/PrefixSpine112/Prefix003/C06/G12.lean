/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1803 2048 108199 122880 48391375013 10000000000 43669544655226058725186642220)
    (Row.mk 108199 122880 54109 61440 48391375013 10000000000 21836599431128968949679892947)
    (Row.mk 54109 61440 36079 40960 48391375013 10000000000 14558951014937931922618630241)
    (Row.mk 36079 40960 3383 3840 12102613937 2500000000 1365015850090617972068541526)
    (Row.mk 3383 3840 21655 24576 12102613937 2500000000 8736832267304403318680509033)
    (Row.mk 21655 24576 18049 20480 12102613937 2500000000 7281302574281109802156204157) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
end
