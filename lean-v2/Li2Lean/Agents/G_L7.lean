/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.LayerInterfaces
public import Li2Lean.Kit.CircleSmoothing

@[expose] public section


namespace Li2Lean

noncomputable section

/-- L7's circle-average statement from docs/6333 §4, proved from the
circle-average logarithm theorem in Mathlib. -/
theorem g_l7_circle_average : L7CircleAverageStatement := by
  intro x z r hr
  simpa only [p0CirclePoint, ContourKit.p0CirclePoint_eq_circleMap] using
    ContourKit.intervalAverage_log_norm_sub_const_eq_log_max x z hr

/-- The finite-valued version of docs/6333 §4 (4.5) on pairwise-distinct
configurations. The distinctness premise is necessary because `Real.log 0`
is finite in Lean, whereas the manuscript's extended logarithmic kernel is
`+∞` at collisions. This transfer remains an explicit obligation. -/
def G_L7FiniteConfigurationTransferDistinct : Prop :=
  P0.finiteConfigurationTransferDistinct

/-- This conditional transfer is retained as a separate proposition and is not
used by the unconditional `Solution` proof. -/
def g_l7_finite_configuration_transfer_obligation : Prop :=
  L7FiniteConfigurationTransfer

end

end Li2Lean

end
