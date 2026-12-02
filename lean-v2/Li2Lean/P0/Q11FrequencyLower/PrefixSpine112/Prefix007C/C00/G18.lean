/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28537 20480 171241 122880 61747096183 10000000000 55688666312286902566123639682)
    (Row.mk 171241 122880 8563 6144 61747096183 10000000000 2784613187687156112770708886)
    (Row.mk 8563 6144 57093 40960 61747096183 10000000000 18565287061132034170342327278)
    (Row.mk 57093 40960 85649 61440 61750190169 10000000000 27849729300624065160276286728)
    (Row.mk 85649 61440 171317 122880 61750190169 10000000000 55703056007301492073286806744)
    (Row.mk 171317 122880 7139 5120 61750190169 10000000000 2321110558398269731684537276) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
end
