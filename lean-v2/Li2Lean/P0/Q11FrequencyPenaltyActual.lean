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
public import Li2Lean.P0.Q11FrequencyPrefixActual
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Assemble
public import Li2Lean.P0.Q11FrequencyRowCheck
public import Li2Lean.P0.Q11FrequencyIntCert
public import Li2Lean.P0.Q11FrequencyPenaltyRowsAgy
public import Li2Lean.P0.Q11PenaltyRowsProducer

@[expose] public section


namespace Li2Lean.P0.Q11Data

open Li2Lean.F_L8
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.CA.Receipt


private theorem chainCheck_of_exact093 {xs : List ReceiptCell} {lo hi : ℚ}
    (h : ExactChain xs lo hi) : CA.Receipt.chainCheck xs lo hi = true := by
  induction h <;> simp_all only [CA.Receipt.chainCheck, Bool.and_eq_true, decide_eq_true_eq, and_self]

private theorem exact_chain_splice093 (xs : List ReceiptCell) (k w : Nat)
    (lo mid hi : ℚ) (h : ExactChain ((xs.drop k).take w) lo mid)
    (t : ExactChain (xs.drop (k + w)) mid hi) : ExactChain (xs.drop k) lo hi := by
  have hn : xs.drop (k + w) ≠ [] := by
    intro he
    rw [he] at t
    cases t
  have hdrop : (xs.drop k).drop w = xs.drop (k + w) := by
    simp only [List.drop_drop]
  have hjoin := exactChain_append hn h t
  rwa [← hdrop, List.take_append_drop] at hjoin

private theorem tailChainChunk040 : ExactChain (q11FrequencyTailCells.drop 40) (253009 / 40960 : ℚ) (81 / 10 : ℚ) :=
  chainCheck_sound (chainCheck_eq_true_of_chainCheckZ (by decide +kernel))

private theorem tailChainSuffix040 : ExactChain (q11FrequencyTailCells.drop 40) (253009 / 40960 : ℚ) (81 / 10 : ℚ) :=
  tailChainChunk040

private theorem tailChainChunk032 : ExactChain ((q11FrequencyTailCells.drop 32).take 8) (9861 / 2560 : ℚ) (253009 / 40960 : ℚ) :=
  chainCheck_sound (chainCheck_eq_true_of_chainCheckZ (by decide +kernel))

private theorem tailChainSuffix032 : ExactChain (q11FrequencyTailCells.drop 32) (9861 / 2560 : ℚ) (81 / 10 : ℚ) :=
  exact_chain_splice093 q11FrequencyTailCells 32 8 (9861 / 2560 : ℚ) (253009 / 40960 : ℚ) (81 / 10 : ℚ)
    tailChainChunk032 tailChainSuffix040

private theorem tailChainChunk024 : ExactChain ((q11FrequencyTailCells.drop 24).take 8) (57219 / 20480 : ℚ) (9861 / 2560 : ℚ) :=
  chainCheck_sound (chainCheck_eq_true_of_chainCheckZ (by decide +kernel))

private theorem tailChainSuffix024 : ExactChain (q11FrequencyTailCells.drop 24) (57219 / 20480 : ℚ) (81 / 10 : ℚ) :=
  exact_chain_splice093 q11FrequencyTailCells 24 8 (57219 / 20480 : ℚ) (9861 / 2560 : ℚ) (81 / 10 : ℚ)
    tailChainChunk024 tailChainSuffix032

private theorem tailChainChunk016 : ExactChain ((q11FrequencyTailCells.drop 16).take 8) (91563 / 40960 : ℚ) (57219 / 20480 : ℚ) :=
  chainCheck_sound (chainCheck_eq_true_of_chainCheckZ (by decide +kernel))

private theorem tailChainSuffix016 : ExactChain (q11FrequencyTailCells.drop 16) (91563 / 40960 : ℚ) (81 / 10 : ℚ) :=
  exact_chain_splice093 q11FrequencyTailCells 16 8 (91563 / 40960 : ℚ) (57219 / 20480 : ℚ) (81 / 10 : ℚ)
    tailChainChunk016 tailChainSuffix024

private theorem tailChainChunk008 : ExactChain ((q11FrequencyTailCells.drop 8).take 8) (39517 / 20480 : ℚ) (91563 / 40960 : ℚ) :=
  chainCheck_sound (chainCheck_eq_true_of_chainCheckZ (by decide +kernel))

private theorem tailChainSuffix008 : ExactChain (q11FrequencyTailCells.drop 8) (39517 / 20480 : ℚ) (81 / 10 : ℚ) :=
  exact_chain_splice093 q11FrequencyTailCells 8 8 (39517 / 20480 : ℚ) (91563 / 40960 : ℚ) (81 / 10 : ℚ)
    tailChainChunk008 tailChainSuffix016

private theorem tailChainChunk000 : ExactChain ((q11FrequencyTailCells.drop 0).take 8) (289 / 160 : ℚ) (39517 / 20480 : ℚ) :=
  chainCheck_sound (chainCheck_eq_true_of_chainCheckZ (by decide +kernel))

private theorem tailChainSuffix000 : ExactChain (q11FrequencyTailCells.drop 0) (289 / 160 : ℚ) (81 / 10 : ℚ) :=
  exact_chain_splice093 q11FrequencyTailCells 0 8 (289 / 160 : ℚ) (39517 / 20480 : ℚ) (81 / 10 : ℚ)
    tailChainChunk000 tailChainSuffix008

theorem q11FrequencyTailCells_chain_check :
    chainCheck q11FrequencyTailCells (289 / 160 : ℚ) (81 / 10 : ℚ) = true :=
  chainCheck_of_exact093 tailChainSuffix000

theorem q11FrequencyTailCells_chain :
    ExactChain q11FrequencyTailCells (289 / 160 : ℚ) (81 / 10 : ℚ) :=
  chainCheck_sound q11FrequencyTailCells_chain_check

theorem q11FrequencyTailCells_check :
    q11FrequencyTailCells.all q11CellCheck = true :=
  all_q11CellCheck_of_all_q11CellCheckZ TailSplit093.all_check

theorem q11FrequencyTailCells_lower :
    Q11FrequencyCellsLower q11FrequencyTailCells := by
  intro c hc t hlo hhi
  exact q11CellCheck_sound (List.all_eq_true.mp q11FrequencyTailCells_check c hc)
    hlo hhi

private theorem tailPenaltyChunk040 :
    penaltyMass (1217 / 200 : ℚ) 0 (q11FrequencyTailCells.drop 40) = 0 :=
  penaltyMass_eq_zero_of_penaltyMassZCheck (by decide +kernel)

private theorem tailPenaltySuffix040 :
    penaltyMass (1217 / 200 : ℚ) 0 (q11FrequencyTailCells.drop 40) = 0 := tailPenaltyChunk040

private theorem tailPenaltyChunk032 :
    penaltyMass (1217 / 200 : ℚ) 0 ((q11FrequencyTailCells.drop 32).take 8) = 0 :=
  penaltyMass_eq_zero_of_penaltyMassZCheck (by decide +kernel)

private theorem tailPenaltySuffix032 :
    penaltyMass (1217 / 200 : ℚ) 0 (q11FrequencyTailCells.drop 32) = 0 := by
  have hsplit : ((q11FrequencyTailCells.drop 32).take 8) ++ (q11FrequencyTailCells.drop 40) = (q11FrequencyTailCells.drop 32) := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (q11FrequencyTailCells.drop 32))
  calc
    _ = penaltyMass (1217 / 200 : ℚ) 0 (((q11FrequencyTailCells.drop 32).take 8) ++ (q11FrequencyTailCells.drop 40)) := congrArg _ hsplit.symm
    _ = _ := by rw [penaltyMass_append, tailPenaltyChunk032, tailPenaltySuffix040, add_zero]

private theorem tailPenaltyChunk024 :
    penaltyMass (1217 / 200 : ℚ) 0 ((q11FrequencyTailCells.drop 24).take 8) = 0 :=
  penaltyMass_eq_zero_of_penaltyMassZCheck (by decide +kernel)

private theorem tailPenaltySuffix024 :
    penaltyMass (1217 / 200 : ℚ) 0 (q11FrequencyTailCells.drop 24) = 0 := by
  have hsplit : ((q11FrequencyTailCells.drop 24).take 8) ++ (q11FrequencyTailCells.drop 32) = (q11FrequencyTailCells.drop 24) := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (q11FrequencyTailCells.drop 24))
  calc
    _ = penaltyMass (1217 / 200 : ℚ) 0 (((q11FrequencyTailCells.drop 24).take 8) ++ (q11FrequencyTailCells.drop 32)) := congrArg _ hsplit.symm
    _ = _ := by rw [penaltyMass_append, tailPenaltyChunk024, tailPenaltySuffix032, add_zero]

private theorem tailPenaltyChunk016 :
    penaltyMass (1217 / 200 : ℚ) 0 ((q11FrequencyTailCells.drop 16).take 8) = 0 :=
  penaltyMass_eq_zero_of_penaltyMassZCheck (by decide +kernel)

private theorem tailPenaltySuffix016 :
    penaltyMass (1217 / 200 : ℚ) 0 (q11FrequencyTailCells.drop 16) = 0 := by
  have hsplit : ((q11FrequencyTailCells.drop 16).take 8) ++ (q11FrequencyTailCells.drop 24) = (q11FrequencyTailCells.drop 16) := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (q11FrequencyTailCells.drop 16))
  calc
    _ = penaltyMass (1217 / 200 : ℚ) 0 (((q11FrequencyTailCells.drop 16).take 8) ++ (q11FrequencyTailCells.drop 24)) := congrArg _ hsplit.symm
    _ = _ := by rw [penaltyMass_append, tailPenaltyChunk016, tailPenaltySuffix024, add_zero]

private theorem tailPenaltyChunk008 :
    penaltyMass (1217 / 200 : ℚ) 0 ((q11FrequencyTailCells.drop 8).take 8) = 0 :=
  penaltyMass_eq_zero_of_penaltyMassZCheck (by decide +kernel)

private theorem tailPenaltySuffix008 :
    penaltyMass (1217 / 200 : ℚ) 0 (q11FrequencyTailCells.drop 8) = 0 := by
  have hsplit : ((q11FrequencyTailCells.drop 8).take 8) ++ (q11FrequencyTailCells.drop 16) = (q11FrequencyTailCells.drop 8) := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (q11FrequencyTailCells.drop 8))
  calc
    _ = penaltyMass (1217 / 200 : ℚ) 0 (((q11FrequencyTailCells.drop 8).take 8) ++ (q11FrequencyTailCells.drop 16)) := congrArg _ hsplit.symm
    _ = _ := by rw [penaltyMass_append, tailPenaltyChunk008, tailPenaltySuffix016, add_zero]

private theorem tailPenaltyChunk000 :
    penaltyMass (1217 / 200 : ℚ) 0 ((q11FrequencyTailCells.drop 0).take 8) = 0 :=
  penaltyMass_eq_zero_of_penaltyMassZCheck (by decide +kernel)

private theorem tailPenaltySuffix000 :
    penaltyMass (1217 / 200 : ℚ) 0 (q11FrequencyTailCells.drop 0) = 0 := by
  have hsplit : ((q11FrequencyTailCells.drop 0).take 8) ++ (q11FrequencyTailCells.drop 8) = (q11FrequencyTailCells.drop 0) := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (q11FrequencyTailCells.drop 0))
  calc
    _ = penaltyMass (1217 / 200 : ℚ) 0 (((q11FrequencyTailCells.drop 0).take 8) ++ (q11FrequencyTailCells.drop 8)) := congrArg _ hsplit.symm
    _ = _ := by rw [penaltyMass_append, tailPenaltyChunk000, tailPenaltySuffix008, add_zero]

theorem q11FrequencyTailCells_penalty :
    penaltyMass (1217 / 200 : ℚ) 0 q11FrequencyTailCells = 0 :=
  tailPenaltySuffix000

def q11FrequencyCellsActual : List ReceiptCell :=
  q11FrequencyPrefixRows ++ q11FrequencyTailCells

theorem q11FrequencyCellsActual_chain :
    ExactChain q11FrequencyCellsActual (1 / 2 : ℚ) (81 / 10 : ℚ) := by
  unfold q11FrequencyCellsActual
  exact exactChain_append
    (List.ne_nil_of_length_pos (by decide +kernel))
    q11FrequencyPrefixRows_chain q11FrequencyTailCells_chain

theorem q11FrequencyCellsActual_lower :
    Q11FrequencyCellsLower q11FrequencyCellsActual := by
  intro c hc t hlo hhi
  rcases List.mem_append.mp hc with hc | hc
  · exact q11FrequencyPrefixRows_lower c hc t hlo hhi
  · exact q11FrequencyTailCells_lower c hc t hlo hhi

theorem q11FrequencyCellsActual_lower_with_zero :
    ∀ c ∈ q11FrequencyCellsActual, ∀ t : ℝ,
      (c.lo : ℝ) ≤ t → t ≤ (c.hi : ℝ) →
        ((c.lower : ℝ) - ((0 : ℚ) : ℝ)) ≤ q11Wmu t := by
  intro c hc t hlo hhi
  simpa using q11FrequencyCellsActual_lower c hc t hlo hhi

theorem q11FrequencyCellsActual_penalty :
    penaltyMass (1217 / 200 : ℚ) 0 q11FrequencyCellsActual =
      (437939106871569 / 409600000000000 : ℚ) := by
  rw [q11FrequencyCellsActual, penaltyMass_append,
    q11FrequencyPrefixRows_penalty, q11FrequencyTailCells_penalty, add_zero]

noncomputable def q11FrequencyPenaltyRowsV13_actual :
    Q11FrequencyPenaltyRowsV13 where
  cells := q11FrequencyCellsActual
  allowance := 0
  chain := q11FrequencyCellsActual_chain
  lower := q11FrequencyCellsActual_lower_with_zero
  mass_le := by
    rw [q11FrequencyFloorQ_eq, q11FrequencyPenaltyUpperQ_eq,
      q11FrequencyCellsActual_penalty]
    norm_num
  integrable :=
    q11FrequencyPenalty_integrable_of_lower_audit q11FrequencyCellsActual 0
      q11FrequencyCellsActual_chain q11FrequencyCellsActual_lower_with_zero
      measurable_q11Wmu

theorem q11FrequencyPenaltyRowsV13_actual_nonempty :
    Nonempty Q11FrequencyPenaltyRowsV13 :=
  ⟨q11FrequencyPenaltyRowsV13_actual⟩

#print axioms q11FrequencyPenaltyRowsV13_actual
end Li2Lean.P0.Q11Data

end
