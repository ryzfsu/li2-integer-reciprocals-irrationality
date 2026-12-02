/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13157 10240 157903 122880 12081085333 2000000000 53160211092368043350416212053)
    (Row.mk 157903 122880 78961 61440 12081085333 2000000000 26581908710402946869848917107)
    (Row.mk 78961 61440 52647 40960 12081085333 2000000000 17722474578558357238672606375)
    (Row.mk 52647 40960 3949 3072 60413365953 10000000000 1329275750924458453928840602)
    (Row.mk 3949 3072 157979 122880 60413365953 10000000000 53174636324718453181528095341)
    (Row.mk 157979 122880 26333 20480 60413365953 10000000000 8863040433149696024745664616) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
end
