/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2903 4096 87109 122880 8089576199 2000000000 39596731198660227823106026196)
    (Row.mk 87109 122880 10891 15360 8089576199 2000000000 4950052113325815270281596440)
    (Row.mk 10891 15360 29049 40960 8089576199 2000000000 13201367527240543830660999218)
    (Row.mk 29049 40960 43583 61440 40471904651 10000000000 19803894112007360530690691819)
    (Row.mk 43583 61440 17437 24576 40471904651 10000000000 7922294766698990525362580292)
    (Row.mk 17437 24576 7267 10240 40471904651 10000000000 3301263284180957037801954895) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C00
end
