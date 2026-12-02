/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1671 1024 200539 122880 30191846083 5000000000 61223164872439042590266282937)
    (Row.mk 200539 122880 100279 61440 30191846083 5000000000 30613373253472463260933254846)
    (Row.mk 100279 61440 66859 40960 30191846083 5000000000 20410109377522585611801728325)
    (Row.mk 66859 40960 50149 30720 12077122219 2000000000 15308477437327273065976689030)
    (Row.mk 50149 30720 40123 24576 12077122219 2000000000 12247498271434098234373280938)
    (Row.mk 40123 24576 33439 20480 12077122219 2000000000 10206845492692251925893345245) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
end
