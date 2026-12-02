/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18249 10240 219007 122880 61499064907 10000000000 64700546603886651127232336232)
    (Row.mk 219007 122880 109513 61440 61499064907 10000000000 32352060143604479659797512634)
    (Row.mk 109513 61440 14603 8192 61499064907 10000000000 4313846264200321353900554277)
    (Row.mk 14603 8192 27383 15360 61503552083 10000000000 8088908453909435129591402003)
    (Row.mk 27383 15360 219083 122880 61503552083 10000000000 64714841292022188168963748260)
    (Row.mk 219083 122880 36517 20480 61503552083 10000000000 10786402490874364681987525382) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
end
