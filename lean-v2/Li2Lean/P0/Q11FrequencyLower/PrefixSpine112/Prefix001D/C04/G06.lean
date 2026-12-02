/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14819 20480 88933 122880 2060459007 500000000 39950410749331974348743313643)
    (Row.mk 88933 122880 11119 15360 2060459007 500000000 4994261668348073997163691457)
    (Row.mk 11119 15360 29657 40960 2060459007 500000000 13319258637423400456715013035)
    (Row.mk 29657 40960 8899 12288 8246545033 2000000000 3996145844579764008767322080)
    (Row.mk 8899 12288 89009 122880 8246545033 2000000000 39965140947375742356337246760)
    (Row.mk 89009 122880 7419 10240 8246545033 2000000000 3330735284751111589183881893) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
end
