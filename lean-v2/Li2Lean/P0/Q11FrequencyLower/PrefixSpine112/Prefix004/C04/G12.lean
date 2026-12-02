/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2031 2048 121879 122880 26313441279 5000000000 46294596966496845542885923322)
    (Row.mk 121879 122880 60949 61440 26313441279 5000000000 23149117510158384873145177466)
    (Row.mk 60949 61440 40639 40960 26313441279 5000000000 15433957684530779409229529088)
    (Row.mk 40639 40960 7621 7680 5264310213 1000000000 2894094441645524577706618275)
    (Row.mk 7621 7680 24391 24576 5264310213 1000000000 9261829811705955100083436715)
    (Row.mk 24391 24576 20329 20480 5264310213 1000000000 7718797838366887359662809183) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
end
