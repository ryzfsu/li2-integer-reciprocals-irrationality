/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17413 10240 41795 24576 60791763331 10000000000 12562511798419208271607049791)
    (Row.mk 41795 24576 104497 61440 60791763331 10000000000 31408068415325877873449014200)
    (Row.mk 104497 61440 69671 40960 60791763331 10000000000 20939904886993927846452519406)
    (Row.mk 69671 40960 26129 15360 1899850641 312500000 7852911560385941263897825380)
    (Row.mk 26129 15360 209051 122880 1899850641 312500000 62826870296970400514782234506)
    (Row.mk 209051 122880 6969 4096 1899850641 312500000 2094348270087726649309991243) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
end
