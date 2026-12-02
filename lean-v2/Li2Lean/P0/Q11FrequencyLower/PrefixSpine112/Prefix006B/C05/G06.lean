/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25839 20480 155053 122880 59987914353 10000000000 52619106560436747348192385266)
    (Row.mk 155053 122880 2423 1920 59987914353 10000000000 822229921185687507882135139)
    (Row.mk 2423 1920 51697 40960 59987914353 10000000000 17542107779113231870993494021)
    (Row.mk 51697 40960 15511 12288 29998325631 5000000000 5262993170480671051591341975)
    (Row.mk 15511 12288 155129 122880 29998325631 5000000000 52633540058287922255071636560)
    (Row.mk 155129 122880 12929 10240 29998325631 5000000000 4386429033148850589351659398) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C05
end
