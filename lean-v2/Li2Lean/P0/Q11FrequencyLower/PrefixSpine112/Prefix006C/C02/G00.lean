/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 655 512 157219 122880 60308877537 10000000000 53030374208516205135919378939)
    (Row.mk 157219 122880 78619 61440 60308877537 10000000000 26516990513635717369028714038)
    (Row.mk 78619 61440 52419 40960 60308877537 10000000000 17679195944119364118779502305)
    (Row.mk 52419 40960 39319 30720 30158506453 5000000000 13260298655944741595606364563)
    (Row.mk 39319 30720 31459 24576 30158506453 5000000000 10608960280307368887805751357)
    (Row.mk 31459 24576 26219 20480 30158506453 5000000000 8841401360939085563362516187) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
end
