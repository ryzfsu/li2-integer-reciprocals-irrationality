/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2819 2560 135331 122880 5612487779 1000000000 48865467264201768296689100343)
    (Row.mk 135331 122880 13535 12288 5612487779 1000000000 4886909189940816973616130454)
    (Row.mk 13535 12288 45123 40960 5612487779 1000000000 16290905505714989539197466692)
    (Row.mk 45123 40960 33847 30720 28069138271 5000000000 12219085279354012880675252414)
    (Row.mk 33847 30720 135407 122880 28069138271 5000000000 48879965700225303861672403497)
    (Row.mk 135407 122880 22571 20480 28069138271 5000000000 8147265044262768312267785315) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
end
