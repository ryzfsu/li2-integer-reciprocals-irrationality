/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Checker
public import Li2Lean.P0.CA.Pinned.Root082Successor.CheckpointDecidable

@[expose] public section

/-! Exact one-step interfaces for the original Chunk00 model recurrences.
No arithmetic, rounding point, order of summation, or certificate is changed.
The native emitter is an untrusted witness producer; all receipts use rfl.+-/
namespace Li2Lean.P0.CA.Pinned.ModelState17

open Li2Lean.P0.CA.Pinned

abbrev ContourState := Model × List ℚ × List ℚ

def contourStep (n : ℕ) (r : ContourState) : ContourState :=
  ((r.1.add (Model.ofScaledPoly (QI.smul (2 / (n : ℚ))
      (momentTable.getD n ⟨0, 0⟩)) r.2.1)).round,
    r.2.2, psNext (chunkX0 17) r.2.1 r.2.2)

theorem contour_succ (n : ℕ) :
    contourAux (chunkX0 17) (n + 1) =
      contourStep n (contourAux (chunkX0 17) n) := by
  rfl

def splitStep (p : ℚ × ℚ) (st : Split) : Split :=
  if p.1 = 0 then st
  else if p.2 = chunkSL 17 then { st with accL := st.accL + p.1 }
  else if p.2 = chunkSR 17 then { st with accR := st.accR + p.1 }
  else if 2 * chunkRho ≤ |chunkX0 17 + p.2| then
    { st with model := (termModel p.1 (chunkX0 17) p.2 chunkRho seriesDegree).add st.model }
  else { st with ok := false }

theorem split_cons (p : ℚ × ℚ) (ps : List (ℚ × ℚ)) :
    splitAll (chunkX0 17) chunkRho (chunkSL 17) (chunkSR 17) seriesDegree (p :: ps) =
      splitStep p (splitAll (chunkX0 17) chunkRho (chunkSL 17) (chunkSR 17) seriesDegree ps) := by
  rfl

end Li2Lean.P0.CA.Pinned.ModelState17

end
