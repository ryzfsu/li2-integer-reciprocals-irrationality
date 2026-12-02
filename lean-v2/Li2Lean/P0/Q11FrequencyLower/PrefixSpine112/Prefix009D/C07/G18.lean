/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34541 20480 41453 24576 12138357191 2000000000 12498103932091747392157425669)
    (Row.mk 41453 24576 51821 30720 12138357191 2000000000 15623524561280535578828876393)
    (Row.mk 51821 30720 69101 40960 12138357191 2000000000 20832558940477347068793674416)
    (Row.mk 69101 40960 103661 61440 60694997721 10000000000 31250627694694934250429341142)
    (Row.mk 103661 61440 207341 122880 60694997721 10000000000 62504833948997058733675241345)
    (Row.mk 207341 122880 27 16 60694997721 10000000000 8139116210970709128633613) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
end
