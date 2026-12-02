/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1061 640 203731 122880 7563862729 1250000000 61824756056179422741146128028)
    (Row.mk 203731 122880 20375 12288 7563862729 1250000000 6182833621991562894809574232)
    (Row.mk 20375 12288 67923 40960 7563862729 1250000000 20610638791675187700932001060)
    (Row.mk 67923 40960 50947 30720 60513510979 10000000000 15458874130377680884605768150)
    (Row.mk 50947 30720 203807 122880 60513510979 10000000000 61839076659372608237562576614)
    (Row.mk 203807 122880 33971 20480 60513510979 10000000000 10307109464768785805385529130) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
end
