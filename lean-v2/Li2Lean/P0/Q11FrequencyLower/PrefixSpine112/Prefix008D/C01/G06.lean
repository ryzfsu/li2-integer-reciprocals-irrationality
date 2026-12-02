/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6323 4096 189709 122880 471771113 78125000 59180137559577703742645220626)
    (Row.mk 189709 122880 5929 3840 471771113 78125000 1849491391344673670768104156)
    (Row.mk 5929 3840 63249 40960 471771113 78125000 19729103825548769089277662220)
    (Row.mk 63249 40960 94883 61440 15095941227 2500000000 29595449210214870583453706658)
    (Row.mk 94883 61440 37957 24576 15095941227 2500000000 11838897070876329347603456561)
    (Row.mk 37957 24576 15817 10240 15095941227 2500000000 4933172689875317593268871323) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
end
