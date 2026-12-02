/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18087 20480 108541 122880 3031604783 625000000 43735316641974721459568900441)
    (Row.mk 108541 122880 1357 1536 3031604783 625000000 546737130117204422946921344)
    (Row.mk 1357 1536 36193 40960 3031604783 625000000 14580874717470738281658412429)
    (Row.mk 36193 40960 54299 61440 48524684141 10000000000 21873138935544204832492115228)
    (Row.mk 54299 61440 108617 122880 48524684141 10000000000 43749931565411041393370794123)
    (Row.mk 108617 122880 9053 10240 48524684141 10000000000 3646132102948850920705576112) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
end
