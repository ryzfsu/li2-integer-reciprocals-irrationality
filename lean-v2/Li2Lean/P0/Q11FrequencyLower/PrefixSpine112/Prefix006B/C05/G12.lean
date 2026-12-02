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

theorem g12 : chainSix packedCoefficients
    (Row.mk 12929 10240 155167 122880 60005372699 10000000000 52640756723304440409353480003)
    (Row.mk 155167 122880 77593 61440 60005372699 10000000000 26322182517422748454489873045)
    (Row.mk 77593 61440 10347 8192 60005372699 10000000000 3509864888827483360959993297)
    (Row.mk 10347 8192 19403 15360 30007039323 5000000000 6581447702000946746248799111)
    (Row.mk 19403 15360 155243 122880 30007039323 5000000000 52655189885634339821484306781)
    (Row.mk 155243 122880 25877 20480 30007039323 5000000000 8776466356882569902708765340) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C05
end
