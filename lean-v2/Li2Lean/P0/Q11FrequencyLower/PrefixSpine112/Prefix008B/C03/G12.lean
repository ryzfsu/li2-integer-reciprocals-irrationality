/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3057 2048 183439 122880 7675110601 1250000000 57995891444206134808491459260)
    (Row.mk 183439 122880 91729 61440 7675110601 1250000000 28999740876806893710344907761)
    (Row.mk 91729 61440 61159 40960 7675110601 1250000000 19334357350857169125699018756)
    (Row.mk 61159 40960 22937 15360 30694277221 5000000000 7250832792635154382600942926)
    (Row.mk 22937 15360 36703 24576 30694277221 5000000000 11602050523828982073780783642)
    (Row.mk 36703 24576 30589 20480 30694277221 5000000000 9668973814460745452101830512) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
end
