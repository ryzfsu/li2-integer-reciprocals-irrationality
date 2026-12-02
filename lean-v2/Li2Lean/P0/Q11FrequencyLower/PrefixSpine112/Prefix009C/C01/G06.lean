/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33439 20480 200653 122880 15096885969 2500000000 61244654546259711042154441599)
    (Row.mk 200653 122880 6271 3840 15096885969 2500000000 1914007378984082715369277810)
    (Row.mk 6271 3840 66897 40960 15096885969 2500000000 20417272566615958665275128910)
    (Row.mk 66897 40960 20071 12288 30194745229 5000000000 6125539926333295487767836337)
    (Row.mk 20071 12288 200729 122880 30194745229 5000000000 61258980817947439693004538593)
    (Row.mk 200729 122880 16729 10240 30194745229 5000000000 5105213530307740519139392068) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
end
