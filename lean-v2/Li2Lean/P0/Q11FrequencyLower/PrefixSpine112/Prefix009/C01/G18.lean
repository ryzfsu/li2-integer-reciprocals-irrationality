/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32261 20480 38717 24576 60278834733 10000000000 11982335384124206113734692126)
    (Row.mk 38717 24576 48401 30720 60278834733 10000000000 14978815478533155535010511911)
    (Row.mk 48401 30720 64541 40960 60278834733 10000000000 19972948966054991782363779763)
    (Row.mk 64541 40960 96821 61440 60278388397 10000000000 29961215936359895767616520350)
    (Row.mk 96821 61440 193661 122880 60278388397 10000000000 59926016837798771638260920144)
    (Row.mk 193661 122880 807 512 60278388397 10000000000 249706674139181734076985888) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
end
