/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2693 5120 64651 122880 29491792633 10000000000 35214418486617656800946618963)
    (Row.mk 64651 122880 6467 12288 29491792633 10000000000 3521815053456709889988451986)
    (Row.mk 6467 12288 21563 40960 29491792633 10000000000 11740627511947113304161108264)
    (Row.mk 21563 40960 16177 30720 2952524669 1000000000 8806403622613803736220591686)
    (Row.mk 16177 30720 64727 122880 2952524669 1000000000 35229346398423552631663926775)
    (Row.mk 64727 122880 10791 20480 2952524669 1000000000 5872179709960195856579496935) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
end
