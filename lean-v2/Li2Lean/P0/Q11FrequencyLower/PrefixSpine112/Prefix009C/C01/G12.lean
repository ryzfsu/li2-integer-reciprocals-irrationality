/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16729 10240 200767 122880 60391450771 10000000000 61266143900570849907901474909)
    (Row.mk 200767 122880 100393 61440 60391450771 10000000000 30634862714291442890184494546)
    (Row.mk 100393 61440 13387 8192 60391450771 10000000000 4084887129848703235488172158)
    (Row.mk 13387 8192 25103 15360 15098356189 2500000000 7659611057251924060211051528)
    (Row.mk 25103 15360 200843 122880 15098356189 2500000000 61280469959438971579181046596)
    (Row.mk 200843 122880 33477 20480 15098356189 2500000000 10214008575333806568068835396) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
end
