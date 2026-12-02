/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6531 5120 156763 122880 7530401639 1250000000 52943806450555759638969125343)
    (Row.mk 156763 122880 78391 61440 7530401639 1250000000 26473706799097619176817148154)
    (Row.mk 78391 61440 52267 40960 7530401639 1250000000 17650340244032997432829603968)
    (Row.mk 52267 40960 7841 6144 30125738749 5000000000 2647731392613491420046307020)
    (Row.mk 7841 6144 156839 122880 30125738749 5000000000 52958234958710552812906922558)
    (Row.mk 156839 122880 26143 20480 30125738749 5000000000 8826973675237328485205052103) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
end
