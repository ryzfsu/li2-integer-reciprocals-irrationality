/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6019 4096 180589 122880 61764729059 10000000000 57457225563407118605914281805)
    (Row.mk 180589 122880 1411 960 61764729059 10000000000 448912636426264058212906260)
    (Row.mk 1411 960 60209 40960 61764729059 10000000000 19154803116989965493725877033)
    (Row.mk 60209 40960 90323 61440 61760454283 10000000000 28734000614316712378880456221)
    (Row.mk 90323 61440 36133 24576 61760454283 10000000000 11494318619110879766658534466)
    (Row.mk 36133 24576 15057 10240 61760454283 10000000000 4789598745977902729203990061) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
end
