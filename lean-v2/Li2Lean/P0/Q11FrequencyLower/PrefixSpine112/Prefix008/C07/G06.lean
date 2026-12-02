/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30247 20480 181501 122880 15421293831 2500000000 57629624635438854603839543202)
    (Row.mk 181501 122880 2269 1536 15421293831 2500000000 720415200262771460095973769)
    (Row.mk 2269 1536 60513 40960 15421293831 2500000000 19212269131984715317604827161)
    (Row.mk 60513 40960 90779 61440 30839668803 5000000000 28820199380119066407385549630)
    (Row.mk 90779 61440 181577 122880 30839668803 5000000000 57643990113875667667046537361)
    (Row.mk 181577 122880 15133 10240 30839668803 5000000000 4803965121405728356773049765) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
end
