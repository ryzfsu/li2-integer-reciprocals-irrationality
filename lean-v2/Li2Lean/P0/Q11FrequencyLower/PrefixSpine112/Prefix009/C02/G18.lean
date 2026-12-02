/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32337 20480 194041 122880 2411040693 400000000 59997714152068594331400347656)
    (Row.mk 194041 122880 9703 6144 2411040693 400000000 3000064945927360235642428311)
    (Row.mk 9703 6144 64693 40960 2411040693 400000000 20001627891862431889146995564)
    (Row.mk 64693 40960 97049 61440 12055156799 2000000000 30004234211595279348193323743)
    (Row.mk 97049 61440 194117 122880 12055156799 2000000000 60012053161358684892283126171)
    (Row.mk 194117 122880 8089 5120 12055156799 2000000000 2500651578753890205801717939) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
end
