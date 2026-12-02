/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17897 20480 107401 122880 48122962117 10000000000 43516045776371354999252160067)
    (Row.mk 107401 122880 5371 6144 48122962117 10000000000 2175985050848547880822838295)
    (Row.mk 5371 6144 35813 40960 48122962117 10000000000 14507785410944879029219604053)
    (Row.mk 35813 40960 53729 61440 24071106989 5000000000 21763505711984312535051244157)
    (Row.mk 53729 61440 107477 122880 24071106989 5000000000 43530666590379151085834393491)
    (Row.mk 107477 122880 4479 5120 24071106989 5000000000 1813930072169685105109803619) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
end
