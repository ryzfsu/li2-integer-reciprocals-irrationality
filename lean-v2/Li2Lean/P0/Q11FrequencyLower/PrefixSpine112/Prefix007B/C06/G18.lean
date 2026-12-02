/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5677 4096 170329 122880 12338781227 2000000000 55515975196803796368538915472)
    (Row.mk 170329 122880 42587 30720 12338781227 2000000000 13879893301879195637663032063)
    (Row.mk 42587 30720 56789 40960 12338781227 2000000000 18507723735438682132974044202)
    (Row.mk 56789 40960 85193 61440 30848715063 5000000000 27763384596601951926765505815)
    (Row.mk 85193 61440 34081 24576 30848715063 5000000000 11106073433636534049353324312)
    (Row.mk 34081 24576 7101 5120 30848715063 5000000000 2313915213802277512634353397) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
end
