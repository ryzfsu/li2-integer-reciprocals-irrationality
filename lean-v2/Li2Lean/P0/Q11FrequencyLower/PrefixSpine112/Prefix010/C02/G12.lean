/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3475 2048 208519 122880 3797774233 625000000 62726688395393255898142364594)
    (Row.mk 208519 122880 104269 61440 3797774233 625000000 31365133215893951858909700444)
    (Row.mk 104269 61440 69519 40960 3797774233 625000000 20911281486641012889999334359)
    (Row.mk 69519 40960 3259 1920 30383891013 5000000000 980272226246876154989648791)
    (Row.mk 3259 1920 41719 24576 30383891013 5000000000 12548200098284084460974785281)
    (Row.mk 41719 24576 34769 20480 30383891013 5000000000 10457429749130916056685749918) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
end
