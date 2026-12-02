/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13033 20480 78217 122880 18251194991 5000000000 37868051793274313962794998855)
    (Row.mk 78217 122880 19559 30720 18251194991 5000000000 9467938483941264316038277238)
    (Row.mk 19559 30720 5217 8192 18251194991 5000000000 2525030402714701850499283959)
    (Row.mk 5217 8192 39137 61440 36529023631 10000000000 18939579054075865464588523779)
    (Row.mk 39137 61440 78293 122880 36529023631 10000000000 37882860138069667852057194934)
    (Row.mk 78293 122880 3263 5120 36529023631 10000000000 1578606755436888966154284215) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
end
