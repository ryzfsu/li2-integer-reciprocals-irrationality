/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1023 640 39287 24576 15071661803 2500000000 12089864189311408633310662004)
    (Row.mk 39287 24576 98227 61440 15071661803 2500000000 30226452268485505818653314682)
    (Row.mk 98227 61440 65491 40960 15071661803 2500000000 20152162706052137382813931965)
    (Row.mk 65491 40960 49123 30720 60287368207 10000000000 15115017922528721420812901847)
    (Row.mk 49123 30720 196511 122880 60287368207 10000000000 60463655252848072831771696140)
    (Row.mk 196511 122880 6551 4096 60287368207 10000000000 2015574626878587126363318783) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
end
