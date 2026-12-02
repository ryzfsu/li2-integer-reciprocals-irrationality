/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7457 10240 89503 122880 8288793839 2000000000 40060874803051276630176994286)
    (Row.mk 89503 122880 44761 61440 8288793839 2000000000 20032278222662246951557611034)
    (Row.mk 44761 61440 29847 40960 8288793839 2000000000 13356079351964795322730748922)
    (Row.mk 29847 40960 2239 3072 41467367541 10000000000 1001797990869242276535711011)
    (Row.mk 2239 3072 89579 122880 41467367541 10000000000 40075601181959144132649802860)
    (Row.mk 89579 122880 14933 20480 41467367541 10000000000 6679880449578579474511055632) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
end
