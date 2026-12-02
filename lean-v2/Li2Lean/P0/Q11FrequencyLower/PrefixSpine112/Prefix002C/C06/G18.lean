/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16833 20480 101017 122880 45888214597 10000000000 42286443546178396200719406381)
    (Row.mk 101017 122880 25259 30720 45888214597 10000000000 10572526866250543742186947084)
    (Row.mk 25259 30720 6737 8192 45888214597 10000000000 2819584757124605574957603264)
    (Row.mk 6737 8192 50537 61440 5738608321 1250000000 21148717610893063674070395326)
    (Row.mk 50537 61440 101093 122880 5738608321 1250000000 42301099059760308842147528000)
    (Row.mk 101093 122880 4213 5120 5738608321 1250000000 1762698452949942847127856823) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C06
end
