/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2921 5120 70123 122880 32508521793 10000000000 36287375991981857545783802437)
    (Row.mk 70123 122880 35071 61440 32508521793 10000000000 18145547593030056851588302358)
    (Row.mk 35071 61440 23387 40960 32508521793 10000000000 12098271445827277121633040656)
    (Row.mk 23387 40960 3509 6144 16269160447 5000000000 1814926672313006115537243959)
    (Row.mk 3509 6144 70199 122880 16269160447 5000000000 36302252512408092797074793236)
    (Row.mk 70199 122880 11703 20480 16269160447 5000000000 6050995255989807259966689115) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
end
