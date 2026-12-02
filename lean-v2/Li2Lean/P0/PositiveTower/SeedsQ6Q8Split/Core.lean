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

public import Li2Lean.P0.P0PositiveTowerSeeds
public import Li2Lean.P0.PositiveTower.SeedTablesQ6Q7

@[expose] public section


set_option maxRecDepth 100000

/-! q = 6, 7, 8 finite seed boundary.

The tables are integer numerator/denominator data.  The three Boolean checks
below are closed Nat/Int computations: no Rat arithmetic, gcd, powers, or
well-founded recursion is used by the kernel.  The bridge lemmas
are named proof obligations for the tower producer; they connect the table to
the actual source matrix and will be filled by the per-q tower workers.
-/

namespace Li2Lean.P0.PositiveTower.Q6Q8

noncomputable section

open Li2Lean.P0.PositiveBase
open Li2Lean.P0.PositiveTower
open SeedTables
open SeedTablesQ6Q7

def q6q8Prime : Nat -> Nat
  | 6 => 13
  | 7 => 11
  | 8 => 247229
  | _ => 0

def q6q8Num : Nat -> List (List Int)
  | 6 => num6
  | 7 => num7
  | 8 => SeedTables.num8
  | _ => []

def q6q8Den : Nat -> List (List Nat)
  | 6 => den6
  | 7 => den7
  | 8 => SeedTables.den8
  | _ => []

def q6q8Res : Nat -> List (List Nat)
  | 6 => res6
  | 7 => res7
  | 8 => SeedTables.res8
  | _ => []

def q6q8Inv : Nat -> List (List Nat)
  | 6 => inv6
  | 7 => inv7
  | 8 => SeedTables.inv8
  | _ => []

def getI (L : List (List Int)) (i j : Nat) : Int :=
  (L.getD i []).getD j 0

def getN (L : List (List Nat)) (i j : Nat) : Nat :=
  (L.getD i []).getD j 0

/-! ## Kernel-cheap integer checks -/

def residueCheck (q : Nat) : Bool :=
  let p := q6q8Prime q
  (List.range 8).all fun i => (List.range 8).all fun j =>
    getN (q6q8Den q) i j % p != 0 &&
      (getI (q6q8Num q) i j -
          (getN (q6q8Res q) i j : Int) * (getN (q6q8Den q) i j : Int)) %
            (p : Int) == 0

def inverseCheck (q : Nat) : Bool :=
  let p := q6q8Prime q
  (List.range 8).all fun i => (List.range 8).all fun j =>
    ((List.range 8).foldl
      (fun s k => s + getN (q6q8Res q) i k * getN (q6q8Inv q) k j) 0) % p ==
      (if i = j then 1 else 0)

def baseCheck (q : Nat) : Bool :=
  let p := q6q8Prime q
  10 < p && q % p != 0 && (q - 1) % p != 0

theorem residue_check_q6 : residueCheck 6 = true := by decide
theorem residue_check_q7 : residueCheck 7 = true := by decide
theorem residue_check_q8 : residueCheck 8 = true := by decide

theorem inverse_check_q6 : inverseCheck 6 = true := by decide
theorem inverse_check_q7 : inverseCheck 7 = true := by decide
theorem inverse_check_q8 : inverseCheck 8 = true := by decide

theorem base_check_q6 : baseCheck 6 = true := by decide
theorem base_check_q7 : baseCheck 7 = true := by decide
theorem base_check_q8 : baseCheck 8 = true := by decide

theorem prime_q6 : Nat.Prime (q6q8Prime 6) := by norm_num [q6q8Prime]
theorem prime_q7 : Nat.Prime (q6q8Prime 7) := by norm_num [q6q8Prime]
theorem prime_q8 : Nat.Prime (q6q8Prime 8) := by norm_num [q6q8Prime]

theorem prime_gt_ten_q6 : 10 < q6q8Prime 6 := by norm_num [q6q8Prime]
theorem prime_gt_ten_q7 : 10 < q6q8Prime 7 := by norm_num [q6q8Prime]
theorem prime_gt_ten_q8 : 10 < q6q8Prime 8 := by norm_num [q6q8Prime]

/-! ## Matrix forms and named source bridge obligations -/

def residueMatrix (q : Nat) :
    Matrix (Fin 8) (Fin 8) (ZMod (q6q8Prime q)) :=
  fun i j => (getN (q6q8Res q) i j : ZMod (q6q8Prime q))

def inverseMatrix (q : Nat) :
    Matrix (Fin 8) (Fin 8) (ZMod (q6q8Prime q)) :=
  fun i j => (getN (q6q8Inv q) i j : ZMod (q6q8Prime q))

def seedMatrix (q : Nat) : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => (p0MatrixQ (q : Rat) 4 i j).eval 0


end

end Li2Lean.P0.PositiveTower.Q6Q8

end
