/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34161 20480 40997 24576 60570759127 10000000000 12412205685545490218492508903)
    (Row.mk 40997 24576 51251 30720 60570759127 10000000000 15516152006331914451412995491)
    (Row.mk 51251 30720 68341 40960 60570759127 10000000000 20689395871466578384094348903)
    (Row.mk 68341 40960 102521 61440 30286799347 5000000000 31035883597472579273514038484)
    (Row.mk 102521 61440 205061 122880 30286799347 5000000000 62075346766965403060725660719)
    (Row.mk 205061 122880 1709 1024 30286799347 5000000000 517324386087182861837348265) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
end
