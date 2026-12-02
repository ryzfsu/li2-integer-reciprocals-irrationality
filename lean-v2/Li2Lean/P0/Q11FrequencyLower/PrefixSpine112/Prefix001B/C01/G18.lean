/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13413 20480 80497 122880 37553447007 10000000000 38312043945267746765584132413)
    (Row.mk 80497 122880 20129 30720 37553447007 10000000000 9578935415220942420735473483)
    (Row.mk 20129 30720 5369 8192 37553447007 10000000000 2554629289350286013521797250)
    (Row.mk 5369 8192 40277 61440 7515871223 2000000000 19161568491694899985001612295)
    (Row.mk 40277 61440 80573 122880 7515871223 2000000000 38326834590300786477649332485)
    (Row.mk 80573 122880 1679 2560 7515871223 2000000000 798552753354119438947088649) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
end
