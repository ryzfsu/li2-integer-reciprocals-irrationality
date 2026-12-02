/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11181 10240 134191 122880 13963584709 2500000000 48647957034753203965787317548)
    (Row.mk 134191 122880 13421 12288 13963584709 2500000000 4865158272529277940990428108)
    (Row.mk 13421 12288 44743 40960 13963584709 2500000000 16218402799375798803400302711)
    (Row.mk 44743 40960 16781 15360 6983497691 1250000000 6082354256657626583573739937)
    (Row.mk 16781 15360 134267 122880 6983497691 1250000000 48662459690697584688171526131)
    (Row.mk 134267 122880 22381 20480 6983497691 1250000000 8111014218406844628949063306) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
end
