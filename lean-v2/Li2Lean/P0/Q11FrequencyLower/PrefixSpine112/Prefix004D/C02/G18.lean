/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22001 20480 26405 24576 55326938119 10000000000 9646902249030165903145788918)
    (Row.mk 26405 24576 33011 30720 55326938119 10000000000 12059534745076427534397969728)
    (Row.mk 33011 30720 44021 40960 55326938119 10000000000 16080588899098825876034955765)
    (Row.mk 44021 40960 66041 61440 27670520237 5000000000 24122697198063614715464927609)
    (Row.mk 66041 61440 132101 122880 27670520237 5000000000 48249022076802061736922595014)
    (Row.mk 132101 122880 1101 1024 27670520237 5000000000 402105414494375579038491654) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C02
end
