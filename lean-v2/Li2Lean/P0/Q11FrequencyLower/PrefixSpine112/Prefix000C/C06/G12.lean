/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1195 2048 71719 122880 1666640443 500000000 36599640832638829115685394304)
    (Row.mk 71719 122880 35869 61440 1666640443 500000000 18301678244377458222136156772)
    (Row.mk 35869 61440 23919 40960 1666640443 500000000 12202357367765626851306379273)
    (Row.mk 23919 40960 2243 3840 16680937171 5000000000 1144087114883668108412773574)
    (Row.mk 2243 3840 14359 24576 16680937171 5000000000 7322900641541813187022385532)
    (Row.mk 14359 24576 11969 20480 16680937171 5000000000 6103036449600764569968240096) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
end
