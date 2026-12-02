/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1761 1280 33815 24576 61609916017 10000000000 11055696006382597940014138124)
    (Row.mk 33815 24576 84547 61440 61609916017 10000000000 27641039417041417205053443824)
    (Row.mk 84547 61440 56371 40960 61609916017 10000000000 18428559208061583497133712662)
    (Row.mk 56371 40960 42283 30720 61613995899 10000000000 13822319100555273613911429084)
    (Row.mk 42283 30720 169151 122880 61613995899 10000000000 55292875168194222193132021783)
    (Row.mk 169151 122880 5639 4096 61613995899 10000000000 1843215797403549632431930877) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
end
