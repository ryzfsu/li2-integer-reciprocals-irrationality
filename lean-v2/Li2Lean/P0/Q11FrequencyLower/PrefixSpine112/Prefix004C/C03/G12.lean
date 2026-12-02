/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2145 2048 128719 122880 27244246221 5000000000 47603005069532342095341913529)
    (Row.mk 128719 122880 64369 61440 27244246221 5000000000 23803318014382522728205876760)
    (Row.mk 64369 61440 42919 40960 27244246221 5000000000 15870088989700387610974672395)
    (Row.mk 42919 40960 16097 15360 54503288701 10000000000 5951737236318127159012048354)
    (Row.mk 16097 15360 25759 24576 54503288701 10000000000 9523505758620186096019273033)
    (Row.mk 25759 24576 21469 20480 54503288701 10000000000 7936859946128870470428277779) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
end
