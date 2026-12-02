/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4081 4096 122449 122880 52788547673 10000000000 46403729663917033433326241977)
    (Row.mk 122449 122880 30617 30720 52788547673 10000000000 11601841775876598978116659566)
    (Row.mk 30617 30720 40829 40960 52788547673 10000000000 15470334840898666370524635018)
    (Row.mk 40829 40960 61253 61440 52804649351 10000000000 23207320960745319545540240255)
    (Row.mk 61253 61440 24505 24576 52804649351 10000000000 9283655859979022076245716739)
    (Row.mk 24505 24576 2553 2560 52804649351 10000000000 967123263706545957972724337) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
end
