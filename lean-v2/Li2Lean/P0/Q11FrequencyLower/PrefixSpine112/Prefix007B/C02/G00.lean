/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3503 2560 168163 122880 15385341871 2500000000 55105723289532918144332429391)
    (Row.mk 168163 122880 84091 61440 15385341871 2500000000 27554661336873413138445678248)
    (Row.mk 84091 61440 56067 40960 15385341871 2500000000 18370974015259652788974060472)
    (Row.mk 56067 40960 8411 6144 61545829399 10000000000 2755826070281585049942876817)
    (Row.mk 8411 6144 168239 122880 61545829399 10000000000 55120120753307440125676874240)
    (Row.mk 168239 122880 28043 20480 61545829399 10000000000 9187286681468093511519649475) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
end
