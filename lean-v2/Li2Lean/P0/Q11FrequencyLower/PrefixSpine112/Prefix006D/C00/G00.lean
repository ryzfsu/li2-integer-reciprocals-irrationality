/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 833 640 31991 24576 2427227527 400000000 10709923344695253292173811106)
    (Row.mk 31991 24576 79987 61440 2427227527 400000000 26776610801148113230976537075)
    (Row.mk 79987 61440 53331 40960 2427227527 400000000 17852275489280451569533063073)
    (Row.mk 53331 40960 40003 30720 15172004747 2500000000 13390107830028582893530490595)
    (Row.mk 40003 30720 160031 122880 15172004747 2500000000 53564036159117836700413842359)
    (Row.mk 160031 122880 5335 4096 15172004747 2500000000 1785588032828484966606596998) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
end
