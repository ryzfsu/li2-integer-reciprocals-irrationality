/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16463 10240 39515 24576 60304728973 10000000000 12132864018558638627759229612)
    (Row.mk 39515 24576 98797 61440 60304728973 10000000000 30333951566192112504176586320)
    (Row.mk 98797 61440 65871 40960 60304728973 10000000000 20223828720948151967615505581)
    (Row.mk 65871 40960 193 120 12061165637 2000000000 59252997250171390057954055)
    (Row.mk 193 120 197651 122880 12061165637 2000000000 60678652196378984768725505426)
    (Row.mk 197651 122880 6589 4096 12061165637 2000000000 2022741173315217225859663339) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
end
