/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 261 256 125299 122880 53579000379 10000000000 46949120248440278852905529896)
    (Row.mk 125299 122880 62659 61440 53579000379 10000000000 23476377340415262219480142869)
    (Row.mk 62659 61440 41779 40960 53579000379 10000000000 15652129697841218645027658204)
    (Row.mk 41779 40960 31339 30720 53594507823 10000000000 11740005871631061660579198692)
    (Row.mk 31339 30720 25075 24576 53594507823 10000000000 9392731571967373684253284840)
    (Row.mk 25075 24576 20899 20480 53594507823 10000000000 7827882035577681948779083817) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
end
