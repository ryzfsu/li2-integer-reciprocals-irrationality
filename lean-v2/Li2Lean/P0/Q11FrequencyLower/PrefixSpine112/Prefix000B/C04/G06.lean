/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11171 20480 13409 24576 15427161521 5000000000 7136858745192824300020553883)
    (Row.mk 13409 24576 8383 15360 15427161521 5000000000 4461002500949233401697515481)
    (Row.mk 8383 15360 22361 40960 15427161521 5000000000 11897248748122608921286654794)
    (Row.mk 22361 40960 33551 61440 30885845687 10000000000 17847736218150023793124321788)
    (Row.mk 33551 61440 67121 122880 30885845687 10000000000 35699198583404571082097310750)
    (Row.mk 67121 122880 1119 2048 30885845687 10000000000 595048744761590543702115934) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C04
end
