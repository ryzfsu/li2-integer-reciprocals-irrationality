/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3437 2048 206239 122880 30317741921 5000000000 62297263643771671202349517140)
    (Row.mk 206239 122880 103129 61440 30317741921 5000000000 31150421340832221473438463833)
    (Row.mk 103129 61440 68759 40960 30317741921 5000000000 20768140570375243257627474279)
    (Row.mk 68759 40960 25787 15360 30319267509 5000000000 7788500091519623077168980053)
    (Row.mk 25787 15360 41263 24576 30319267509 5000000000 12462315948951932016007385502)
    (Row.mk 41263 24576 34389 20480 30319267509 5000000000 10385859791489201403925691544) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C05
end
