/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2373 2048 142399 122880 57691545697 10000000000 50212658236668744136528076534)
    (Row.mk 142399 122880 71209 61440 57691545697 10000000000 25108138315875032870203513792)
    (Row.mk 71209 61440 47479 40960 57691545697 10000000000 16739965003576802491988906858)
    (Row.mk 47479 40960 17807 15360 57703389399 10000000000 6277939171701656169182204458)
    (Row.mk 17807 15360 28495 24576 57703389399 10000000000 10045426344080414072970143953)
    (Row.mk 28495 24576 23749 20480 57703389399 10000000000 8371791675183391414035882063) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
end
