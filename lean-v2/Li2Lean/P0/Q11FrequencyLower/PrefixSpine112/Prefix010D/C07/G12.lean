/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18477 10240 221743 122880 61719102531 10000000000 65215080112949284911003719067)
    (Row.mk 221743 122880 110881 61440 61719102531 10000000000 32609326362583769551208266153)
    (Row.mk 110881 61440 73927 40960 61719102531 10000000000 21740741776678693539883848398)
    (Row.mk 73927 40960 5545 3072 30861891327 5000000000 1630644948188902928938049904)
    (Row.mk 5545 3072 221819 122880 30861891327 5000000000 65229370517728856143776622360)
    (Row.mk 221819 122880 36973 20480 30861891327 5000000000 10872157183425917456529025168) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C07
end
