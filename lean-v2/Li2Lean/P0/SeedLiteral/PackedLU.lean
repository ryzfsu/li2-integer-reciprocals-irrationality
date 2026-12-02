/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.PackedLU

set_option autoImplicit false

/-- Little-endian base `2^20` packing. -/
def pk : List Nat → Nat
  | [] => 0
  | x :: xs => x + 1048576 * pk xs

/-- The linear combination of the packed rows, with coefficients from one row of `L`. -/
def dp : List Nat → List Nat → Nat
  | l :: ls, p :: ps => l * p + dp ls ps
  | _, _ => 0

/-- Compare the packed digits with a row of `A` modulo `83`. -/
def cmp : List Nat → Nat → Bool
  | [], _ => true
  | a :: as, d => Nat.beq (a % 83) (d % 1048576 % 83) && cmp as (d / 1048576)

def okRow (r : List Nat) : Bool := Nat.beq r.length 64 && r.all (fun x => Nat.blt x 83)

def okTab (t : List (List Nat)) : Bool := Nat.beq t.length 64 && t.all okRow

def rows (t : Array (Array Nat)) : List (List Nat) := t.toList.map Array.toList

def packedU : List Nat := (rows uTable).map pk

def checkRows : List (List Nat) → List (List Nat) → Bool
  | a :: as, l :: ls => cmp a (dp l packedU) && checkRows as ls
  | [], [] => true
  | _, _ => false

def checkAll : Bool :=
  okTab (rows aTable) && okTab (rows lTable) && okTab (rows uTable) &&
  checkRows (rows aTable) (rows lTable)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem checkAll_eq_true : checkAll = true := by decide +kernel

open scoped BigOperators

private theorem list_bang_zero {α : Type} [Inhabited α] (x : α) (xs : List α) :
    (x :: xs)[0]! = x := rfl

private theorem list_bang_succ {α : Type} [Inhabited α] (x : α) (xs : List α) (i : Nat) :
    (x :: xs)[i + 1]! = xs[i]! := rfl

private theorem list_bang_pos {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs[i]! = xs[i]'hi := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (Nat.not_lt_zero _ hi).elim
    | cons x xs => rfl
  | succ i ih =>
    cases xs with
    | nil => exact (Nat.not_lt_zero _ hi).elim
    | cons x xs => exact ih xs (Nat.lt_of_succ_lt_succ hi)

private theorem mem_get! {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs[i]! ∈ xs := by
  rw [list_bang_pos xs i hi]
  exact List.getElem_mem hi

private theorem cmp_sound (as v : List Nat) (hv : ∀ x ∈ v, x < 1048576)
    (h : cmp as (pk v) = true) (j : Nat) (ha : j < as.length) (hj : j < v.length) :
    as[j]! % 83 = v[j]! % 83 := by
  induction as generalizing v j with
  | nil => exact (Nat.not_lt_zero _ ha).elim
  | cons a as ih =>
    cases v with
    | nil => exact (Nat.not_lt_zero _ hj).elim
    | cons x xs =>
      have hx := hv x List.mem_cons_self
      have hmod : pk (x :: xs) % 1048576 = x := by
        rw [pk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : pk (x :: xs) / 1048576 = pk xs := by
        rw [pk, Nat.add_mul_div_left _ _ (y := 1048576) (by decide),
          Nat.div_eq_of_lt hx, Nat.zero_add]
      change (Nat.beq (a % 83) (pk (x :: xs) % 1048576 % 83) &&
        cmp as (pk (x :: xs) / 1048576)) = true at h
      rw [hmod, hdiv] at h
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
      cases j with
      | zero => simpa only [list_bang_zero] using Nat.eq_of_beq_eq_true head
      | succ j =>
        simpa only [list_bang_succ] using
          ih xs (fun y hy => hv y (List.mem_cons_of_mem x hy)) tail j
            (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hj)

private def vsum : List Nat → List (List Nat) → List Nat
  | l :: ls, u :: us => List.zipWith (fun x y => l * x + y) u (vsum ls us)
  | _, _ => List.replicate 64 0

private theorem vsum_length (ls : List Nat) (us : List (List Nat))
    (hu : ∀ u ∈ us, (u : List Nat).length = 64) : (vsum ls us).length = 64 := by
  induction ls generalizing us with
  | nil => simp only [vsum, List.length_replicate]
  | cons l ls ih =>
    cases us with
    | nil => simp only [vsum, List.length_replicate]
    | cons u us =>
      rw [vsum, List.length_zipWith, hu u List.mem_cons_self,
        ih us (fun r hr => hu r (List.mem_cons_of_mem u hr)),
        Nat.min_eq_left (Nat.le_refl 64)]

private theorem pk_axpy (c : Nat) (xs ys : List Nat) (h : xs.length = ys.length) :
    pk (List.zipWith (fun x y => c * x + y) xs ys) = c * pk xs + pk ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      change (0 : Nat) = c * 0 + 0
      rw [Nat.mul_zero, Nat.zero_add]
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change (c * x + y) + 1048576 * pk (List.zipWith (fun a b => c * a + b) xs ys) =
        c * (x + 1048576 * pk xs) + (y + 1048576 * pk ys)
      rw [ih ys (Nat.succ.inj h), Nat.mul_add 1048576, Nat.mul_left_comm 1048576 c,
        Nat.mul_add c]
      calc
        _ = c * x + (y + (c * (1048576 * pk xs) + 1048576 * pk ys)) :=
          Nat.add_assoc _ _ _
        _ = c * x + (c * (1048576 * pk xs) + (y + 1048576 * pk ys)) :=
          congrArg (fun z => c * x + z) (Nat.add_left_comm _ _ _)
        _ = _ := (Nat.add_assoc _ _ _).symm

private theorem pk_zero_row (n : Nat) : pk (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, pk, ih, Nat.mul_zero, Nat.zero_add]

private theorem dp_packed (ls : List Nat) (us : List (List Nat))
    (hu : ∀ u ∈ us, (u : List Nat).length = 64) : dp ls (us.map pk) = pk (vsum ls us) := by
  induction ls generalizing us with
  | nil => simp only [dp, vsum, pk_zero_row]
  | cons l ls ih =>
    cases us with
    | nil => simp only [List.map_nil, dp, vsum, pk_zero_row]
    | cons u us =>
      have tail : ∀ r ∈ us, (r : List Nat).length = 64 :=
        fun r hr => hu r (List.mem_cons_of_mem u hr)
      rw [List.map_cons, dp, ih us tail, vsum,
        pk_axpy l u _ ((hu u List.mem_cons_self).trans (vsum_length ls us tail).symm)]

private theorem zero_row_get (j : Nat) (hj : j < 64) : (List.replicate 64 (0 : Nat))[j]! = 0 := by
  have h : j < (List.replicate 64 (0 : Nat)).length := List.length_replicate.symm ▸ hj
  rw [list_bang_pos _ _ h, List.getElem_replicate]

private theorem vsum_step (l : Nat) (ls u : List Nat) (us : List (List Nat))
    (hu : ∀ r ∈ u :: us, (r : List Nat).length = 64) (j : Nat) (hj : j < 64) :
    (vsum (l :: ls) (u :: us))[j]! = l * u[j]! + (vsum ls us)[j]! := by
  have head := hu u List.mem_cons_self
  have tail := vsum_length ls us (fun r hr => hu r (List.mem_cons_of_mem u hr))
  have hzip : j < (List.zipWith (fun x y => l * x + y) u (vsum ls us)).length := by
    simpa only [List.length_zipWith, head, tail, Nat.min_eq_left (Nat.le_refl 64)] using hj
  rw [vsum, list_bang_pos _ _ hzip, List.getElem_zipWith,
    list_bang_pos u j (head.symm ▸ hj), list_bang_pos (vsum ls us) j (tail.symm ▸ hj)]

private theorem vsum_le (ls : List Nat) (us : List (List Nat))
    (hl : ∀ l ∈ ls, l < 83)
    (hu : ∀ u ∈ us, (u : List Nat).length = 64 ∧ ∀ x ∈ u, x < 83)
    (j : Nat) (hj : j < 64) : (vsum ls us)[j]! ≤ ls.length * 6724 := by
  induction ls generalizing us with
  | nil =>
    simpa only [vsum, zero_row_get j hj] using Nat.zero_le (([] : List Nat).length * 6724)
  | cons l ls ih =>
    cases us with
    | nil =>
      simpa only [vsum, zero_row_get j hj] using Nat.zero_le ((l :: ls).length * 6724)
    | cons u us =>
      obtain ⟨hlen, hentries⟩ := hu u List.mem_cons_self
      have hprod : l * u[j]! ≤ 6724 :=
        Nat.mul_le_mul (Nat.le_of_lt_succ (hl l List.mem_cons_self))
          (Nat.le_of_lt_succ (hentries _ (mem_get! u j (hlen.symm ▸ hj))))
      have htail := ih us (fun x hx => hl x (List.mem_cons_of_mem l hx))
        (fun r hr => hu r (List.mem_cons_of_mem u hr))
      rw [vsum_step l ls u us (fun r hr => (hu r hr).1) j hj, List.length_cons,
        Nat.add_one_mul, Nat.add_comm (ls.length * 6724)]
      exact Nat.add_le_add hprod htail

private theorem vsum_dot (ls : List Nat) (us : List (List Nat)) (hlen : ls.length = us.length)
    (hu : ∀ u ∈ us, (u : List Nat).length = 64) (j : Nat) (hj : j < 64) :
    (vsum ls us)[j]! = ∑ k ∈ Finset.range ls.length, ls[k]! * (us[k]!)[j]! := by
  induction ls generalizing us with
  | nil =>
    change (List.replicate 64 (0 : Nat))[j]! =
      ∑ k ∈ Finset.range 0, ([] : List Nat)[k]! * (us[k]!)[j]!
    simp only [zero_row_get j hj, Finset.range_zero, Finset.sum_empty]
  | cons l ls ih =>
    cases us with
    | nil => cases hlen
    | cons u us =>
      rw [vsum_step l ls u us hu j hj, List.length_cons, Finset.sum_range_succ']
      simp only [list_bang_zero, list_bang_succ]
      rw [ih us (Nat.succ.inj hlen) (fun r hr => hu r (List.mem_cons_of_mem u hr)), Nat.add_comm]

private theorem okTab_sound (t : List (List Nat)) (h : okTab t = true) :
    t.length = 64 ∧ ∀ r ∈ t, (r : List Nat).length = 64 ∧ ∀ x ∈ r, x < 83 := by
  change (Nat.beq t.length 64 && t.all okRow) = true at h
  obtain ⟨ht, hrows⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Nat.eq_of_beq_eq_true ht, ?_⟩
  intro r hr
  have hr' : okRow r = true := List.all_eq_true.mp hrows r hr
  change (Nat.beq r.length 64 && r.all (fun x => Nat.blt x 83)) = true at hr'
  obtain ⟨hlen, hentries⟩ := Bool.and_eq_true_iff.mp hr'
  refine ⟨Nat.eq_of_beq_eq_true hlen, ?_⟩
  intro x hx
  have hentry : Nat.blt x 83 = true := List.all_eq_true.mp hentries x hx
  simpa only [Nat.blt_eq] using hentry

private theorem checkRows_at (as ls : List (List Nat)) (h : checkRows as ls = true)
    (i : Nat) (hi : i < as.length) : cmp as[i]! (dp ls[i]! packedU) = true := by
  induction as generalizing ls i with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons a as ih =>
    cases ls with
    | nil => cases h
    | cons l ls =>
      change (cmp a (dp l packedU) && checkRows as ls) = true at h
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | zero => simpa only [list_bang_zero] using head
      | succ i =>
        simpa only [list_bang_succ] using ih ls tail i (Nat.lt_of_succ_lt_succ hi)

private theorem array_entry {α : Type} [Inhabited α] (t : Array α) (i : Nat)
    (hi : i < t.toList.length) : t.toList[i]! = t[i]! := by
  have hs : i < t.size := hi
  calc
    t.toList[i]! = t.toList[i]'hi := list_bang_pos _ _ hi
    _ = t[i]'hs := rfl
    _ = t[i]! := by
      change t[i]'hs = (if h : i < t.size then t[i]'h else _)
      exact (dif_pos hs).symm

private theorem rows_get (t : Array (Array Nat)) (i : Nat) (hi : i < (rows t).length) :
    (rows t)[i]! = (t[i]!).toList := by
  have hi' : i < t.toList.length := by simpa only [rows, List.length_map] using hi
  have hiMap : i < (t.toList.map Array.toList).length := by simpa only [rows] using hi
  change (t.toList.map Array.toList)[i]! = (t[i]!).toList
  rw [list_bang_pos (t.toList.map Array.toList) i hiMap, List.getElem_map]
  exact congrArg Array.toList ((list_bang_pos t.toList i hi').symm.trans (array_entry t i hi'))

private theorem row_entry (t : Array (Array Nat)) (i j : Nat) (hi : i < (rows t).length)
    (hj : j < ((rows t)[i]!).length) : ((rows t)[i]!)[j]! = (t[i]!)[j]! := by
  rw [rows_get t i hi] at hj ⊢
  exact array_entry (t[i]!) j hj

/-- The Boolean certificate checks the original matrix product over `ZMod 83`. -/
theorem sound (h : checkAll = true) (i j : Fin 64) : aMat i j = (lMat * uMat) i j := by
  have checks : okTab (rows aTable) = true ∧ okTab (rows lTable) = true ∧
      okTab (rows uTable) = true ∧ checkRows (rows aTable) (rows lTable) = true := by
    simpa only [checkAll, Bool.and_eq_true_iff, and_assoc] using h
  obtain ⟨ha, hl, hu, hcheck⟩ := checks
  have hA := okTab_sound (rows aTable) ha
  have hL := okTab_sound (rows lTable) hl
  have hU := okTab_sound (rows uTable) hu
  have hiA : i.val < (rows aTable).length := hA.1.symm ▸ i.isLt
  have hiL : i.val < (rows lTable).length := hL.1.symm ▸ i.isLt
  let a := (rows aTable)[i.val]!
  let l := (rows lTable)[i.val]!
  let us := rows uTable
  have haLen : a.length = 64 := (hA.2 _ (mem_get! _ _ hiA)).1
  have hlRow : l.length = 64 ∧ ∀ x ∈ l, x < 83 := hL.2 _ (mem_get! _ _ hiL)
  have huShape : ∀ u ∈ us, (u : List Nat).length = 64 := fun u hu => (hU.2 u hu).1
  have hcmp : cmp a (dp l packedU) = true := checkRows_at _ _ hcheck _ hiA
  have hd : dp l packedU = pk (vsum l us) := dp_packed l us huShape
  rw [hd] at hcmp
  have hvLen := vsum_length l us huShape
  have noCarry : ∀ x ∈ vsum l us, x < 1048576 := by
    intro x hx
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hx
    have hk' : k < 64 := hvLen ▸ hk
    have hle := vsum_le l us hlRow.2 hU.2 k hk'
    rw [hlRow.1, list_bang_pos _ _ hk, heq] at hle
    exact Nat.lt_of_le_of_lt hle (by decide)
  have haIdx : j.val < a.length := haLen.symm ▸ j.isLt
  have hcong := cmp_sound a (vsum l us) noCarry hcmp j.val haIdx (hvLen.symm ▸ j.isLt)
  have hdot : ((vsum l us)[j.val]! : F83) = (lMat * uMat) i j := by
    rw [vsum_dot l us (hlRow.1.trans hU.1.symm) huShape j.val j.isLt, hlRow.1, Nat.cast_sum,
      Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun k => (↑(l[k]! * (us[k]!)[j.val]!) : F83))]
    apply Finset.sum_congr rfl
    intro k _
    have hkL : k.val < l.length := hlRow.1.symm ▸ k.isLt
    have hkU : k.val < us.length := hU.1.symm ▸ k.isLt
    have hjU : j.val < (us[k.val]!).length := (huShape _ (mem_get! _ _ hkU)).symm ▸ j.isLt
    have hlEntry : l[k.val]! = (lTable[i.val]!)[k.val]! :=
      row_entry lTable i.val k.val hiL hkL
    have huEntry : (us[k.val]!)[j.val]! = (uTable[k.val]!)[j.val]! :=
      row_entry uTable k.val j.val hkU hjU
    simp only [Nat.cast_mul, hlEntry, huEntry, lMat, uMat]
  have hcast := congrArg (fun n : Nat => (n : F83)) hcong
  have haEntry : a[j.val]! = (aTable[i.val]!)[j.val]! := row_entry aTable i.val j.val hiA haIdx
  simpa only [haEntry, ZMod.natCast_mod, aMat, hdot] using hcast

end Li2Lean.P0.SeedLiteral.PackedLU
end
