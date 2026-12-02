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

public import Mathlib
public import Li2Lean.AllN.P0ActualTowerProducer
public import Li2Lean.P0.PositiveTower.SeedTables345

@[expose] public section


set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# Positive P0 tower seed checks for q = 3, 4, 5

This module records the finite integer data used by the q-specific tower
stubs.  The tables are kept as `Int`/`Nat` lists, and all finite checks below
are Boolean checks over those lists.  The source-to-table equalities remain
named proof obligations (`tower_q3_seed_residue`, etc.); they are not hidden
inside a data-bearing structure.

The rows are generated from the M = 4 source matrix in
the proof plan and use the v13 auxiliary
primes 17, 53, and 11.  q = 5 and q = 7 both use p = 11; the base-unit
checks below record that 11 divides neither 5 nor 4.
-/

namespace Li2Lean.P0.PositiveTower.SeedChecks345

noncomputable section

open Li2Lean.P0.PositiveBase
open Li2Lean.P0.PositiveTower.SeedTables345

/-! ## Fixed q = 3, 4, 5 data -/

def towerPrime : ℕ → ℕ
  | 3 => 17
  | 4 => 53
  | 5 => 11
  | _ => 0

def numTable : ℕ → List (List Int)
  | 3 => num3
  | 4 => num4
  | 5 => num5
  | _ => []

def denTable : ℕ → List (List Nat)
  | 3 => den3
  | 4 => den4
  | 5 => den5
  | _ => []

def residueTable : ℕ → List (List Nat)
  | 3 => res3
  | 4 => res4
  | 5 => res5
  | _ => []

def inverseTable : ℕ → List (List Nat)
  | 3 => inv3
  | 4 => inv4
  | 5 => inv5
  | _ => []

def getInt (L : List (List Int)) (i j : ℕ) : Int :=
  (L.getD i []).getD j 0

def getNat (L : List (List Nat)) (i j : ℕ) : Nat :=
  (L.getD i []).getD j 0

/-! ## Pure integer Boolean checks -/

/-- Every denominator is a p-unit and every numerator has the listed residue. -/
def residueCheck (q : ℕ) : Bool :=
  let p := towerPrime q
  (List.range 8).all fun i => (List.range 8).all fun j =>
    getNat (denTable q) i j % p != 0 &&
      (getInt (numTable q) i j -
        (getNat (residueTable q) i j : Int) *
          (getNat (denTable q) i j : Int)) % (p : Int) == 0

/-- The listed inverse is a right inverse modulo the listed prime. -/
def inverseCheck (q : ℕ) : Bool :=
  let p := towerPrime q
  (List.range 8).all fun i => (List.range 8).all fun j =>
    ((List.range 8).foldl
      (fun s k => s + getNat (residueTable q) i k *
        getNat (inverseTable q) k j) 0) % p ==
      (if i = j then 1 else 0)

theorem residueCheck_q3 : residueCheck 3 = true := by decide
theorem residueCheck_q4 : residueCheck 4 = true := by decide
theorem residueCheck_q5 : residueCheck 5 = true := by decide

theorem inverseCheck_q3 : inverseCheck 3 = true := by decide
theorem inverseCheck_q4 : inverseCheck 4 = true := by decide
theorem inverseCheck_q5 : inverseCheck 5 = true := by decide

/-! ## Prime and base-unit checks -/

theorem q3_prime : Nat.Prime (towerPrime 3) := by norm_num [towerPrime]
theorem q4_prime : Nat.Prime (towerPrime 4) := by norm_num [towerPrime]
theorem q5_prime : Nat.Prime (towerPrime 5) := by norm_num [towerPrime]

theorem q3_base_conditions :
    10 < towerPrime 3 ∧
      ¬ (towerPrime 3 : ℤ) ∣ (3 : ℤ) ∧
      ¬ (towerPrime 3 : ℤ) ∣ (3 : ℤ) - 1 := by
  norm_num [towerPrime]

theorem q4_base_conditions :
    10 < towerPrime 4 ∧
      ¬ (towerPrime 4 : ℤ) ∣ (4 : ℤ) ∧
      ¬ (towerPrime 4 : ℤ) ∣ (4 : ℤ) - 1 := by
  norm_num [towerPrime]

theorem q5_base_conditions :
    10 < towerPrime 5 ∧
      ¬ (towerPrime 5 : ℤ) ∣ (5 : ℤ) ∧
      ¬ (towerPrime 5 : ℤ) ∣ (5 : ℤ) - 1 := by
  norm_num [towerPrime]

/-! ## Concrete matrix views -/

def listMat (p : ℕ) (L : List (List Nat)) :
    Matrix (Fin 8) (Fin 8) (ZMod p) :=
  fun i j => (getNat L i j : ZMod p)

def residueMatrix (q : ℕ) :
    Matrix (Fin 8) (Fin 8) (ZMod (towerPrime q)) :=
  listMat (towerPrime q) (residueTable q)

def inverseMatrix (q : ℕ) :
    Matrix (Fin 8) (Fin 8) (ZMod (towerPrime q)) :=
  listMat (towerPrime q) (inverseTable q)

/-! A denominator-explicit rational residue.  This is the same expression as
`Rat.cast_def`, but does not require a prime instance merely to state a
finite certificate. -/

def ratResidue (p : ℕ) (x : ℚ) : ZMod p :=
  (x.num : ZMod p) * (x.den : ZMod p)⁻¹

/-! ## Named q-specific source obligations -/

def q3InRange : InRange (3 : ℤ) := by norm_num [InRange]
def q4InRange : InRange (4 : ℤ) := by norm_num [InRange]
def q5InRange : InRange (5 : ℤ) := by norm_num [InRange]


end

end Li2Lean.P0.PositiveTower.SeedChecks345

end
