/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1727 2048 103639 122880 9365010887 2000000000 42791812487120013967297797343)
    (Row.mk 103639 122880 51829 61440 9365010887 2000000000 21397736375534746962172767227)
    (Row.mk 51829 61440 34559 40960 9365010887 2000000000 14266377663001953230445821217)
    (Row.mk 34559 40960 6481 7680 46845123913 10000000000 2675174575058486545274547241)
    (Row.mk 6481 7680 20743 24576 46845123913 10000000000 8561290677373188029947746592)
    (Row.mk 20743 24576 17289 20480 46845123913 10000000000 7135018924467165794124567153) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
end
