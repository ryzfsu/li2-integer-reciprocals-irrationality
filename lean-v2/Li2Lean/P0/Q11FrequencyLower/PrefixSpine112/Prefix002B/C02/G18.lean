/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15921 20480 19109 24576 8769014551 2000000000 8246016832363548040617812608)
    (Row.mk 19109 24576 23891 30720 8769014551 2000000000 10308439036514116582799212184)
    (Row.mk 23891 30720 31861 40960 8769014551 2000000000 13745809367071000140502430685)
    (Row.mk 31861 40960 47801 61440 4386698419 1000000000 20620550013647555293386451164)
    (Row.mk 47801 61440 95621 122880 4386698419 1000000000 41244771924310562111941451363)
    (Row.mk 95621 122880 797 1024 4386698419 1000000000 343737031602225978795577941) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
end
