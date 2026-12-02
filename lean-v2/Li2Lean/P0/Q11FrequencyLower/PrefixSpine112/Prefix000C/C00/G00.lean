/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 179 320 13751 24576 15892359659 5000000000 7203896212047439056142839183)
    (Row.mk 13751 24576 34387 61440 15892359659 5000000000 18011601680202846986140789552)
    (Row.mk 34387 61440 22931 40960 15892359659 5000000000 12008975205652964880539770746)
    (Row.mk 22931 40960 17203 30720 31815221243 10000000000 9007661957477578681255188291)
    (Row.mk 17203 30720 68831 122880 31815221243 10000000000 36034369999273465915272975853)
    (Row.mk 68831 122880 2295 4096 31815221243 10000000000 1201269737502061805492877514) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
end
