/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15399 10240 184807 122880 60960395253 10000000000 58254367126755842284001835909)
    (Row.mk 184807 122880 92413 61440 60960395253 10000000000 29128978344349567309372944591)
    (Row.mk 92413 61440 12323 8192 60960395253 10000000000 3884103082688731250107868066)
    (Row.mk 12323 8192 5777 3840 60945937817 10000000000 1820785493176664076959166437)
    (Row.mk 5777 3840 184883 122880 60945937817 10000000000 58268725312667885056965196132)
    (Row.mk 184883 122880 30817 20480 60945937817 10000000000 9712052472229462894082502498) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
end
