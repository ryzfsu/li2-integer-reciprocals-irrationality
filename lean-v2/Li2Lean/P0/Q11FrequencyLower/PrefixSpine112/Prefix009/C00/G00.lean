/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 251 160 192787 122880 12057612091 2000000000 59761098610787820995258519294)
    (Row.mk 192787 122880 96403 61440 12057612091 2000000000 29882342001984604525529070073)
    (Row.mk 96403 61440 12855 8192 12057612091 2000000000 3984551292506635258075163527)
    (Row.mk 12855 8192 48211 30720 30143605383 5000000000 14942963690420124800763243998)
    (Row.mk 48211 30720 192863 122880 30143605383 5000000000 59775440126213838377477158501)
    (Row.mk 192863 122880 32147 20480 30143605383 5000000000 9963170913533544051371026747) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
end
