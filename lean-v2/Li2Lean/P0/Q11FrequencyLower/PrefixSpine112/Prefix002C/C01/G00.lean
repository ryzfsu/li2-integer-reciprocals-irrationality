/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4099 5120 19679 24576 11231072299 2500000000 8356112206033114522057013370)
    (Row.mk 19679 24576 49207 61440 11231072299 2500000000 20892114368675679771685543273)
    (Row.mk 49207 61440 32811 40960 11231072299 2500000000 13929298805529759959686678056)
    (Row.mk 32811 40960 24613 30720 44945536401 10000000000 10447891016971672958785442135)
    (Row.mk 24613 30720 98471 122880 44945536401 10000000000 41795231691250950990542074868)
    (Row.mk 98471 122880 3283 4096 44945536401 10000000000 1393296642889647009550985482) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
end
