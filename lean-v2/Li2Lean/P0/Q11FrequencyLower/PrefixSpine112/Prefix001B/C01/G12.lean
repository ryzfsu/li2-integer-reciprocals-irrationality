/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6697 10240 80383 122880 4687697017 1250000000 38289856889828003177786964161)
    (Row.mk 80383 122880 40201 61440 4687697017 1250000000 19146777411568798886963126454)
    (Row.mk 40201 61440 26807 40960 4687697017 1250000000 12765750906712884267621868440)
    (Row.mk 26807 40960 2011 3072 37527520359 10000000000 957523764521042121577173660)
    (Row.mk 2011 3072 80459 122880 37527520359 10000000000 38304648405257206388849981392)
    (Row.mk 80459 122880 13413 20480 37527520359 10000000000 6384724365565954275383604472) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
end
