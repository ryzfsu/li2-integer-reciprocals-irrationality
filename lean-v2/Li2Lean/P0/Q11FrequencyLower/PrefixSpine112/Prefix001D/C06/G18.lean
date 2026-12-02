/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15009 20480 90073 122880 1667091891 400000000 40171310315688733862617140306)
    (Row.mk 90073 122880 22523 30720 1667091891 400000000 10043747752662507185724400552)
    (Row.mk 22523 30720 30037 40960 1667091891 400000000 13392890558056240794744841856)
    (Row.mk 30037 40960 9013 12288 1668022009 400000000 4018235230625345511966000711)
    (Row.mk 9013 12288 90149 122880 1668022009 400000000 40186032906912864042961971535)
    (Row.mk 90149 122880 3757 5120 1668022009 400000000 1674571394839815958759791233) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
end
