/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2525 2048 151519 122880 11883337789 2000000000 51947698501913330099845271753)
    (Row.mk 151519 122880 75769 61440 11883337789 2000000000 25975654775362962478011860728)
    (Row.mk 75769 61440 50519 40960 11883337789 2000000000 17318306861665816963864995619)
    (Row.mk 50519 40960 18947 15360 59426353693 10000000000 6494816450591367456147172086)
    (Row.mk 18947 15360 30319 24576 59426353693 10000000000 10392428521985884423288426530)
    (Row.mk 30319 24576 25269 20480 59426353693 10000000000 8660958933432654721069825418) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
end
