/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 491 640 94291 122880 43359592667 10000000000 40987668509567838023515608068)
    (Row.mk 94291 122880 9431 12288 43359592667 10000000000 4099134243054939872263638913)
    (Row.mk 9431 12288 31443 40960 43359592667 10000000000 13665005440643251064567282218)
    (Row.mk 31443 40960 23587 30720 43381802921 10000000000 10249672545929214781570308865)
    (Row.mk 23587 30720 94367 122880 43381802921 10000000000 41002364015918671293781255219)
    (Row.mk 94367 122880 15731 20480 43381802921 10000000000 6834339636423856925801632046) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
end
