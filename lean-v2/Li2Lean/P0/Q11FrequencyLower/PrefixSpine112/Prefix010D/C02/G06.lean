/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 7311 4096 219349 122880 61526052659 10000000000 64764871753158431562523077859)
    (Row.mk 219349 122880 27421 15360 61526052659 10000000000 8096055662649405709738687823)
    (Row.mk 27421 15360 73129 40960 61526052659 10000000000 21590672947242671693409441311)
    (Row.mk 73129 40960 109703 61440 30765282809 5000000000 32387796187378990859561275889)
    (Row.mk 109703 61440 43885 24576 30765282809 5000000000 12955833180057277453516017813)
    (Row.mk 43885 24576 18287 10240 30765282809 5000000000 5398561618192872760167622808) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
end
