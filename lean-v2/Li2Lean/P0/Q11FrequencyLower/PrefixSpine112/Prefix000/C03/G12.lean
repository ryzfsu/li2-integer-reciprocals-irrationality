/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5253 10240 12611 24576 1141072671 400000000 6980151659124689195336682031)
    (Row.mk 12611 24576 31537 61440 1141072671 400000000 17452247158960786182698468244)
    (Row.mk 31537 61440 21031 40960 1141072671 400000000 11636076764091622935813124360)
    (Row.mk 21031 40960 7889 15360 28562430403 10000000000 4363995777337340902042451765)
    (Row.mk 7889 15360 63131 122880 28562430403 10000000000 34915702097208532720559079429)
    (Row.mk 63131 122880 2105 4096 28562430403 10000000000 1163981264260655455577747436) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
end
