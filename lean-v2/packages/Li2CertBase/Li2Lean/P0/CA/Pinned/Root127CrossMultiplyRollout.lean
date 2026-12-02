/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Checker

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.Root127CrossMultiplyRollout
open Li2Lean.P0.CA.Pinned

/- Project-owned source-derived Int cross-products and generic field algebra.
   No closed rational decision or source-data replacement. -/
theorem scalar_eq_div (s m D d : ℕ) (n : ℤ)
    (hD : D ≠ 0) (hd : d ≠ 0)
    (h : (s : ℤ) * (m : ℤ) * (d : ℤ) = n * (D : ℤ)) :
    (s : ℚ) * (m : ℚ) / (D : ℚ) = (n : ℚ) / (d : ℚ) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  apply (div_eq_div_iff hDq hdq).2
  exact_mod_cast h

theorem doubled_eq_div (m D d : ℕ) (n : ℤ)
    (hD : D ≠ 0) (hd : d ≠ 0)
    (h : (64 : ℤ) * (m : ℤ) * (d : ℤ) = n * (D : ℤ)) :
    2 * (32 * (m : ℚ) / (D : ℚ)) = (n : ℚ) / (d : ℚ) := by
  have hs : 2 * (32 * (m : ℚ) / (D : ℚ)) = 64 * (m : ℚ) / (D : ℚ) := by ring
  exact hs.trans (scalar_eq_div 64 m D d n hD hd h)

theorem signed_div {x : ℚ} {n : ℤ} {d : ℕ}
    (h : x = (n : ℚ) / (d : ℚ)) : -x = ((-n : ℤ) : ℚ) / (d : ℚ) := by
  simpa only [Int.cast_neg, neg_div] using congrArg Neg.neg h

theorem negative_doubled {x : ℚ} {n : ℤ} {d : ℕ}
    (h : 2 * x = (n : ℚ) / (d : ℚ)) : -2 * x = ((-n : ℤ) : ℚ) / (d : ℚ) := by
  simpa only [neg_mul] using signed_div h

theorem half_shift (k : ℕ) :
    (1 / 2 : ℚ) + (k : ℚ) / 32 = (16 + (k : ℚ)) / 32 := by ring

theorem quarter_shift (k : ℕ) :
    (1 / 4 : ℚ) + (k : ℚ) / 32 = (8 + (k : ℚ)) / 32 := by ring

theorem shift_eq_div (b k : ℕ) (a : ℤ) (d : ℕ) (hd : d ≠ 0)
    (h : ((b : ℤ) + (k : ℤ)) * (d : ℤ) = a * 32) :
    ((b : ℚ) + (k : ℚ)) / 32 = (a : ℚ) / (d : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  apply (div_eq_div_iff (by norm_num : (32 : ℚ) ≠ 0) hdq).2
  exact_mod_cast h

theorem freq000_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 0 0 = (31249999996 : ℕ) := by decide +kernel
theorem freq000_cross : (32 : ℤ) * 31249999996 * 7812500000 = 7812499999 * 1000000000000 := by decide +kernel
theorem freq000_coefficient : rhoF 0 = (7812499999 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq000_mass]
  exact scalar_eq_div 32 31249999996 1000000000000 7812500000 7812499999 (by decide +kernel) (by decide +kernel) freq000_cross
theorem freq000_negative : -rhoF 0 = (-7812499999 / 7812500000 : ℚ) :=
  signed_div freq000_coefficient
theorem freq000_left_shift : (1 / 2 : ℚ) + (1 : ℚ) / 32 = (17 / 32 : ℚ) :=
  (half_shift 1).trans (shift_eq_div 16 1 17 32 (by decide +kernel) (by decide +kernel))
theorem freq000_right_shift : (1 / 2 : ℚ) + (0 : ℚ) / 32 = (1 / 2 : ℚ) :=
  (half_shift 0).trans (shift_eq_div 16 0 1 2 (by decide +kernel) (by decide +kernel))
theorem freq000_pair : ([(-rhoF 0, 1 / 2 + ((0 + 1 : ℕ) : ℚ) / 32), (rhoF 0, 1 / 2 + (0 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-7812499999 / 7812500000 : ℚ), (17 / 32 : ℚ)), ((7812499999 / 7812500000 : ℚ), (1 / 2 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq000_negative freq000_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq000_coefficient freq000_right_shift) rfl)

theorem freq001_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 1 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq001_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq001_coefficient : rhoF 1 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq001_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq001_cross
theorem freq001_negative : -rhoF 1 = (-1 / 1 : ℚ) :=
  signed_div freq001_coefficient
theorem freq001_left_shift : (1 / 2 : ℚ) + (2 : ℚ) / 32 = (9 / 16 : ℚ) :=
  (half_shift 2).trans (shift_eq_div 16 2 9 16 (by decide +kernel) (by decide +kernel))
theorem freq001_right_shift : (1 / 2 : ℚ) + (1 : ℚ) / 32 = (17 / 32 : ℚ) :=
  (half_shift 1).trans (shift_eq_div 16 1 17 32 (by decide +kernel) (by decide +kernel))
theorem freq001_pair : ([(-rhoF 1, 1 / 2 + ((1 + 1 : ℕ) : ℚ) / 32), (rhoF 1, 1 / 2 + (1 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (9 / 16 : ℚ)), ((1 / 1 : ℚ), (17 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq001_negative freq001_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq001_coefficient freq001_right_shift) rfl)

theorem freq002_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 2 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq002_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq002_coefficient : rhoF 2 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq002_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq002_cross
theorem freq002_negative : -rhoF 2 = (-1 / 1 : ℚ) :=
  signed_div freq002_coefficient
theorem freq002_left_shift : (1 / 2 : ℚ) + (3 : ℚ) / 32 = (19 / 32 : ℚ) :=
  (half_shift 3).trans (shift_eq_div 16 3 19 32 (by decide +kernel) (by decide +kernel))
theorem freq002_right_shift : (1 / 2 : ℚ) + (2 : ℚ) / 32 = (9 / 16 : ℚ) :=
  (half_shift 2).trans (shift_eq_div 16 2 9 16 (by decide +kernel) (by decide +kernel))
theorem freq002_pair : ([(-rhoF 2, 1 / 2 + ((2 + 1 : ℕ) : ℚ) / 32), (rhoF 2, 1 / 2 + (2 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (19 / 32 : ℚ)), ((1 / 1 : ℚ), (9 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq002_negative freq002_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq002_coefficient freq002_right_shift) rfl)

theorem freq003_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 3 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq003_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq003_coefficient : rhoF 3 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq003_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq003_cross
theorem freq003_negative : -rhoF 3 = (-1 / 1 : ℚ) :=
  signed_div freq003_coefficient
theorem freq003_left_shift : (1 / 2 : ℚ) + (4 : ℚ) / 32 = (5 / 8 : ℚ) :=
  (half_shift 4).trans (shift_eq_div 16 4 5 8 (by decide +kernel) (by decide +kernel))
theorem freq003_right_shift : (1 / 2 : ℚ) + (3 : ℚ) / 32 = (19 / 32 : ℚ) :=
  (half_shift 3).trans (shift_eq_div 16 3 19 32 (by decide +kernel) (by decide +kernel))
theorem freq003_pair : ([(-rhoF 3, 1 / 2 + ((3 + 1 : ℕ) : ℚ) / 32), (rhoF 3, 1 / 2 + (3 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (5 / 8 : ℚ)), ((1 / 1 : ℚ), (19 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq003_negative freq003_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq003_coefficient freq003_right_shift) rfl)

theorem freq004_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 4 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq004_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq004_coefficient : rhoF 4 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq004_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq004_cross
theorem freq004_negative : -rhoF 4 = (-1 / 1 : ℚ) :=
  signed_div freq004_coefficient
theorem freq004_left_shift : (1 / 2 : ℚ) + (5 : ℚ) / 32 = (21 / 32 : ℚ) :=
  (half_shift 5).trans (shift_eq_div 16 5 21 32 (by decide +kernel) (by decide +kernel))
theorem freq004_right_shift : (1 / 2 : ℚ) + (4 : ℚ) / 32 = (5 / 8 : ℚ) :=
  (half_shift 4).trans (shift_eq_div 16 4 5 8 (by decide +kernel) (by decide +kernel))
theorem freq004_pair : ([(-rhoF 4, 1 / 2 + ((4 + 1 : ℕ) : ℚ) / 32), (rhoF 4, 1 / 2 + (4 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (21 / 32 : ℚ)), ((1 / 1 : ℚ), (5 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq004_negative freq004_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq004_coefficient freq004_right_shift) rfl)

theorem freq005_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 5 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq005_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq005_coefficient : rhoF 5 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq005_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq005_cross
theorem freq005_negative : -rhoF 5 = (-1 / 1 : ℚ) :=
  signed_div freq005_coefficient
theorem freq005_left_shift : (1 / 2 : ℚ) + (6 : ℚ) / 32 = (11 / 16 : ℚ) :=
  (half_shift 6).trans (shift_eq_div 16 6 11 16 (by decide +kernel) (by decide +kernel))
theorem freq005_right_shift : (1 / 2 : ℚ) + (5 : ℚ) / 32 = (21 / 32 : ℚ) :=
  (half_shift 5).trans (shift_eq_div 16 5 21 32 (by decide +kernel) (by decide +kernel))
theorem freq005_pair : ([(-rhoF 5, 1 / 2 + ((5 + 1 : ℕ) : ℚ) / 32), (rhoF 5, 1 / 2 + (5 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (11 / 16 : ℚ)), ((1 / 1 : ℚ), (21 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq005_negative freq005_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq005_coefficient freq005_right_shift) rfl)

theorem freq006_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 6 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq006_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq006_coefficient : rhoF 6 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq006_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq006_cross
theorem freq006_negative : -rhoF 6 = (-1 / 1 : ℚ) :=
  signed_div freq006_coefficient
theorem freq006_left_shift : (1 / 2 : ℚ) + (7 : ℚ) / 32 = (23 / 32 : ℚ) :=
  (half_shift 7).trans (shift_eq_div 16 7 23 32 (by decide +kernel) (by decide +kernel))
theorem freq006_right_shift : (1 / 2 : ℚ) + (6 : ℚ) / 32 = (11 / 16 : ℚ) :=
  (half_shift 6).trans (shift_eq_div 16 6 11 16 (by decide +kernel) (by decide +kernel))
theorem freq006_pair : ([(-rhoF 6, 1 / 2 + ((6 + 1 : ℕ) : ℚ) / 32), (rhoF 6, 1 / 2 + (6 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (23 / 32 : ℚ)), ((1 / 1 : ℚ), (11 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq006_negative freq006_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq006_coefficient freq006_right_shift) rfl)

theorem freq007_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 7 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq007_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq007_coefficient : rhoF 7 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq007_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq007_cross
theorem freq007_negative : -rhoF 7 = (-1 / 1 : ℚ) :=
  signed_div freq007_coefficient
theorem freq007_left_shift : (1 / 2 : ℚ) + (8 : ℚ) / 32 = (3 / 4 : ℚ) :=
  (half_shift 8).trans (shift_eq_div 16 8 3 4 (by decide +kernel) (by decide +kernel))
theorem freq007_right_shift : (1 / 2 : ℚ) + (7 : ℚ) / 32 = (23 / 32 : ℚ) :=
  (half_shift 7).trans (shift_eq_div 16 7 23 32 (by decide +kernel) (by decide +kernel))
theorem freq007_pair : ([(-rhoF 7, 1 / 2 + ((7 + 1 : ℕ) : ℚ) / 32), (rhoF 7, 1 / 2 + (7 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (3 / 4 : ℚ)), ((1 / 1 : ℚ), (23 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq007_negative freq007_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq007_coefficient freq007_right_shift) rfl)

theorem freq008_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 8 0 = (31250000000 : ℕ) := by decide +kernel
theorem freq008_cross : (32 : ℤ) * 31250000000 * 1 = 1 * 1000000000000 := by decide +kernel
theorem freq008_coefficient : rhoF 8 = (1 / 1 : ℚ) := by
  unfold rhoF
  rw [freq008_mass]
  exact scalar_eq_div 32 31250000000 1000000000000 1 1 (by decide +kernel) (by decide +kernel) freq008_cross
theorem freq008_negative : -rhoF 8 = (-1 / 1 : ℚ) :=
  signed_div freq008_coefficient
theorem freq008_left_shift : (1 / 2 : ℚ) + (9 : ℚ) / 32 = (25 / 32 : ℚ) :=
  (half_shift 9).trans (shift_eq_div 16 9 25 32 (by decide +kernel) (by decide +kernel))
theorem freq008_right_shift : (1 / 2 : ℚ) + (8 : ℚ) / 32 = (3 / 4 : ℚ) :=
  (half_shift 8).trans (shift_eq_div 16 8 3 4 (by decide +kernel) (by decide +kernel))
theorem freq008_pair : ([(-rhoF 8, 1 / 2 + ((8 + 1 : ℕ) : ℚ) / 32), (rhoF 8, 1 / 2 + (8 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1 / 1 : ℚ), (25 / 32 : ℚ)), ((1 / 1 : ℚ), (3 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq008_negative freq008_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq008_coefficient freq008_right_shift) rfl)

theorem freq009_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 9 0 = (26454982375 : ℕ) := by decide +kernel
theorem freq009_cross : (32 : ℤ) * 26454982375 * 250000000 = 211639859 * 1000000000000 := by decide +kernel
theorem freq009_coefficient : rhoF 9 = (211639859 / 250000000 : ℚ) := by
  unfold rhoF
  rw [freq009_mass]
  exact scalar_eq_div 32 26454982375 1000000000000 250000000 211639859 (by decide +kernel) (by decide +kernel) freq009_cross
theorem freq009_negative : -rhoF 9 = (-211639859 / 250000000 : ℚ) :=
  signed_div freq009_coefficient
theorem freq009_left_shift : (1 / 2 : ℚ) + (10 : ℚ) / 32 = (13 / 16 : ℚ) :=
  (half_shift 10).trans (shift_eq_div 16 10 13 16 (by decide +kernel) (by decide +kernel))
theorem freq009_right_shift : (1 / 2 : ℚ) + (9 : ℚ) / 32 = (25 / 32 : ℚ) :=
  (half_shift 9).trans (shift_eq_div 16 9 25 32 (by decide +kernel) (by decide +kernel))
theorem freq009_pair : ([(-rhoF 9, 1 / 2 + ((9 + 1 : ℕ) : ℚ) / 32), (rhoF 9, 1 / 2 + (9 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-211639859 / 250000000 : ℚ), (13 / 16 : ℚ)), ((211639859 / 250000000 : ℚ), (25 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq009_negative freq009_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq009_coefficient freq009_right_shift) rfl)

theorem freq010_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 10 0 = (23168276084 : ℕ) := by decide +kernel
theorem freq010_cross : (32 : ℤ) * 23168276084 * 7812500000 = 5792069021 * 1000000000000 := by decide +kernel
theorem freq010_coefficient : rhoF 10 = (5792069021 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq010_mass]
  exact scalar_eq_div 32 23168276084 1000000000000 7812500000 5792069021 (by decide +kernel) (by decide +kernel) freq010_cross
theorem freq010_negative : -rhoF 10 = (-5792069021 / 7812500000 : ℚ) :=
  signed_div freq010_coefficient
theorem freq010_left_shift : (1 / 2 : ℚ) + (11 : ℚ) / 32 = (27 / 32 : ℚ) :=
  (half_shift 11).trans (shift_eq_div 16 11 27 32 (by decide +kernel) (by decide +kernel))
theorem freq010_right_shift : (1 / 2 : ℚ) + (10 : ℚ) / 32 = (13 / 16 : ℚ) :=
  (half_shift 10).trans (shift_eq_div 16 10 13 16 (by decide +kernel) (by decide +kernel))
theorem freq010_pair : ([(-rhoF 10, 1 / 2 + ((10 + 1 : ℕ) : ℚ) / 32), (rhoF 10, 1 / 2 + (10 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-5792069021 / 7812500000 : ℚ), (27 / 32 : ℚ)), ((5792069021 / 7812500000 : ℚ), (13 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq010_negative freq010_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq010_coefficient freq010_right_shift) rfl)

theorem freq011_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 11 0 = (21287127584 : ℕ) := by decide +kernel
theorem freq011_cross : (32 : ℤ) * 21287127584 * 976562500 = 665222737 * 1000000000000 := by decide +kernel
theorem freq011_coefficient : rhoF 11 = (665222737 / 976562500 : ℚ) := by
  unfold rhoF
  rw [freq011_mass]
  exact scalar_eq_div 32 21287127584 1000000000000 976562500 665222737 (by decide +kernel) (by decide +kernel) freq011_cross
theorem freq011_negative : -rhoF 11 = (-665222737 / 976562500 : ℚ) :=
  signed_div freq011_coefficient
theorem freq011_left_shift : (1 / 2 : ℚ) + (12 : ℚ) / 32 = (7 / 8 : ℚ) :=
  (half_shift 12).trans (shift_eq_div 16 12 7 8 (by decide +kernel) (by decide +kernel))
theorem freq011_right_shift : (1 / 2 : ℚ) + (11 : ℚ) / 32 = (27 / 32 : ℚ) :=
  (half_shift 11).trans (shift_eq_div 16 11 27 32 (by decide +kernel) (by decide +kernel))
theorem freq011_pair : ([(-rhoF 11, 1 / 2 + ((11 + 1 : ℕ) : ℚ) / 32), (rhoF 11, 1 / 2 + (11 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-665222737 / 976562500 : ℚ), (7 / 8 : ℚ)), ((665222737 / 976562500 : ℚ), (27 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq011_negative freq011_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq011_coefficient freq011_right_shift) rfl)

theorem freq012_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 12 0 = (19781522338 : ℕ) := by decide +kernel
theorem freq012_cross : (32 : ℤ) * 19781522338 * 15625000000 = 9890761169 * 1000000000000 := by decide +kernel
theorem freq012_coefficient : rhoF 12 = (9890761169 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq012_mass]
  exact scalar_eq_div 32 19781522338 1000000000000 15625000000 9890761169 (by decide +kernel) (by decide +kernel) freq012_cross
theorem freq012_negative : -rhoF 12 = (-9890761169 / 15625000000 : ℚ) :=
  signed_div freq012_coefficient
theorem freq012_left_shift : (1 / 2 : ℚ) + (13 : ℚ) / 32 = (29 / 32 : ℚ) :=
  (half_shift 13).trans (shift_eq_div 16 13 29 32 (by decide +kernel) (by decide +kernel))
theorem freq012_right_shift : (1 / 2 : ℚ) + (12 : ℚ) / 32 = (7 / 8 : ℚ) :=
  (half_shift 12).trans (shift_eq_div 16 12 7 8 (by decide +kernel) (by decide +kernel))
theorem freq012_pair : ([(-rhoF 12, 1 / 2 + ((12 + 1 : ℕ) : ℚ) / 32), (rhoF 12, 1 / 2 + (12 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-9890761169 / 15625000000 : ℚ), (29 / 32 : ℚ)), ((9890761169 / 15625000000 : ℚ), (7 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq012_negative freq012_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq012_coefficient freq012_right_shift) rfl)

theorem freq013_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 13 0 = (18558390465 : ℕ) := by decide +kernel
theorem freq013_cross : (32 : ℤ) * 18558390465 * 6250000000 = 3711678093 * 1000000000000 := by decide +kernel
theorem freq013_coefficient : rhoF 13 = (3711678093 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq013_mass]
  exact scalar_eq_div 32 18558390465 1000000000000 6250000000 3711678093 (by decide +kernel) (by decide +kernel) freq013_cross
theorem freq013_negative : -rhoF 13 = (-3711678093 / 6250000000 : ℚ) :=
  signed_div freq013_coefficient
theorem freq013_left_shift : (1 / 2 : ℚ) + (14 : ℚ) / 32 = (15 / 16 : ℚ) :=
  (half_shift 14).trans (shift_eq_div 16 14 15 16 (by decide +kernel) (by decide +kernel))
theorem freq013_right_shift : (1 / 2 : ℚ) + (13 : ℚ) / 32 = (29 / 32 : ℚ) :=
  (half_shift 13).trans (shift_eq_div 16 13 29 32 (by decide +kernel) (by decide +kernel))
theorem freq013_pair : ([(-rhoF 13, 1 / 2 + ((13 + 1 : ℕ) : ℚ) / 32), (rhoF 13, 1 / 2 + (13 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3711678093 / 6250000000 : ℚ), (15 / 16 : ℚ)), ((3711678093 / 6250000000 : ℚ), (29 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq013_negative freq013_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq013_coefficient freq013_right_shift) rfl)

theorem freq014_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 14 0 = (17520554296 : ℕ) := by decide +kernel
theorem freq014_cross : (32 : ℤ) * 17520554296 * 3906250000 = 2190069287 * 1000000000000 := by decide +kernel
theorem freq014_coefficient : rhoF 14 = (2190069287 / 3906250000 : ℚ) := by
  unfold rhoF
  rw [freq014_mass]
  exact scalar_eq_div 32 17520554296 1000000000000 3906250000 2190069287 (by decide +kernel) (by decide +kernel) freq014_cross
theorem freq014_negative : -rhoF 14 = (-2190069287 / 3906250000 : ℚ) :=
  signed_div freq014_coefficient
theorem freq014_left_shift : (1 / 2 : ℚ) + (15 : ℚ) / 32 = (31 / 32 : ℚ) :=
  (half_shift 15).trans (shift_eq_div 16 15 31 32 (by decide +kernel) (by decide +kernel))
theorem freq014_right_shift : (1 / 2 : ℚ) + (14 : ℚ) / 32 = (15 / 16 : ℚ) :=
  (half_shift 14).trans (shift_eq_div 16 14 15 16 (by decide +kernel) (by decide +kernel))
theorem freq014_pair : ([(-rhoF 14, 1 / 2 + ((14 + 1 : ℕ) : ℚ) / 32), (rhoF 14, 1 / 2 + (14 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2190069287 / 3906250000 : ℚ), (31 / 32 : ℚ)), ((2190069287 / 3906250000 : ℚ), (15 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq014_negative freq014_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq014_coefficient freq014_right_shift) rfl)

theorem freq015_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 15 0 = (16621332305 : ℕ) := by decide +kernel
theorem freq015_cross : (32 : ℤ) * 16621332305 * 6250000000 = 3324266461 * 1000000000000 := by decide +kernel
theorem freq015_coefficient : rhoF 15 = (3324266461 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq015_mass]
  exact scalar_eq_div 32 16621332305 1000000000000 6250000000 3324266461 (by decide +kernel) (by decide +kernel) freq015_cross
theorem freq015_negative : -rhoF 15 = (-3324266461 / 6250000000 : ℚ) :=
  signed_div freq015_coefficient
theorem freq015_left_shift : (1 / 2 : ℚ) + (16 : ℚ) / 32 = (1 / 1 : ℚ) :=
  (half_shift 16).trans (shift_eq_div 16 16 1 1 (by decide +kernel) (by decide +kernel))
theorem freq015_right_shift : (1 / 2 : ℚ) + (15 : ℚ) / 32 = (31 / 32 : ℚ) :=
  (half_shift 15).trans (shift_eq_div 16 15 31 32 (by decide +kernel) (by decide +kernel))
theorem freq015_pair : ([(-rhoF 15, 1 / 2 + ((15 + 1 : ℕ) : ℚ) / 32), (rhoF 15, 1 / 2 + (15 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3324266461 / 6250000000 : ℚ), (1 / 1 : ℚ)), ((3324266461 / 6250000000 : ℚ), (31 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq015_negative freq015_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq015_coefficient freq015_right_shift) rfl)

theorem freq016_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 16 0 = (15829247554 : ℕ) := by decide +kernel
theorem freq016_cross : (32 : ℤ) * 15829247554 * 15625000000 = 7914623777 * 1000000000000 := by decide +kernel
theorem freq016_coefficient : rhoF 16 = (7914623777 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq016_mass]
  exact scalar_eq_div 32 15829247554 1000000000000 15625000000 7914623777 (by decide +kernel) (by decide +kernel) freq016_cross
theorem freq016_negative : -rhoF 16 = (-7914623777 / 15625000000 : ℚ) :=
  signed_div freq016_coefficient
theorem freq016_left_shift : (1 / 2 : ℚ) + (17 : ℚ) / 32 = (33 / 32 : ℚ) :=
  (half_shift 17).trans (shift_eq_div 16 17 33 32 (by decide +kernel) (by decide +kernel))
theorem freq016_right_shift : (1 / 2 : ℚ) + (16 : ℚ) / 32 = (1 / 1 : ℚ) :=
  (half_shift 16).trans (shift_eq_div 16 16 1 1 (by decide +kernel) (by decide +kernel))
theorem freq016_pair : ([(-rhoF 16, 1 / 2 + ((16 + 1 : ℕ) : ℚ) / 32), (rhoF 16, 1 / 2 + (16 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-7914623777 / 15625000000 : ℚ), (33 / 32 : ℚ)), ((7914623777 / 15625000000 : ℚ), (1 / 1 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq016_negative freq016_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq016_coefficient freq016_right_shift) rfl)

theorem freq017_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 17 0 = (15122198105 : ℕ) := by decide +kernel
theorem freq017_cross : (32 : ℤ) * 15122198105 * 6250000000 = 3024439621 * 1000000000000 := by decide +kernel
theorem freq017_coefficient : rhoF 17 = (3024439621 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq017_mass]
  exact scalar_eq_div 32 15122198105 1000000000000 6250000000 3024439621 (by decide +kernel) (by decide +kernel) freq017_cross
theorem freq017_negative : -rhoF 17 = (-3024439621 / 6250000000 : ℚ) :=
  signed_div freq017_coefficient
theorem freq017_left_shift : (1 / 2 : ℚ) + (18 : ℚ) / 32 = (17 / 16 : ℚ) :=
  (half_shift 18).trans (shift_eq_div 16 18 17 16 (by decide +kernel) (by decide +kernel))
theorem freq017_right_shift : (1 / 2 : ℚ) + (17 : ℚ) / 32 = (33 / 32 : ℚ) :=
  (half_shift 17).trans (shift_eq_div 16 17 33 32 (by decide +kernel) (by decide +kernel))
theorem freq017_pair : ([(-rhoF 17, 1 / 2 + ((17 + 1 : ℕ) : ℚ) / 32), (rhoF 17, 1 / 2 + (17 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3024439621 / 6250000000 : ℚ), (17 / 16 : ℚ)), ((3024439621 / 6250000000 : ℚ), (33 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq017_negative freq017_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq017_coefficient freq017_right_shift) rfl)

theorem freq018_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 18 0 = (14485194529 : ℕ) := by decide +kernel
theorem freq018_cross : (32 : ℤ) * 14485194529 * 31250000000 = 14485194529 * 1000000000000 := by decide +kernel
theorem freq018_coefficient : rhoF 18 = (14485194529 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq018_mass]
  exact scalar_eq_div 32 14485194529 1000000000000 31250000000 14485194529 (by decide +kernel) (by decide +kernel) freq018_cross
theorem freq018_negative : -rhoF 18 = (-14485194529 / 31250000000 : ℚ) :=
  signed_div freq018_coefficient
theorem freq018_left_shift : (1 / 2 : ℚ) + (19 : ℚ) / 32 = (35 / 32 : ℚ) :=
  (half_shift 19).trans (shift_eq_div 16 19 35 32 (by decide +kernel) (by decide +kernel))
theorem freq018_right_shift : (1 / 2 : ℚ) + (18 : ℚ) / 32 = (17 / 16 : ℚ) :=
  (half_shift 18).trans (shift_eq_div 16 18 17 16 (by decide +kernel) (by decide +kernel))
theorem freq018_pair : ([(-rhoF 18, 1 / 2 + ((18 + 1 : ℕ) : ℚ) / 32), (rhoF 18, 1 / 2 + (18 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-14485194529 / 31250000000 : ℚ), (35 / 32 : ℚ)), ((14485194529 / 31250000000 : ℚ), (17 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq018_negative freq018_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq018_coefficient freq018_right_shift) rfl)

theorem freq019_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 19 0 = (13906237426 : ℕ) := by decide +kernel
theorem freq019_cross : (32 : ℤ) * 13906237426 * 15625000000 = 6953118713 * 1000000000000 := by decide +kernel
theorem freq019_coefficient : rhoF 19 = (6953118713 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq019_mass]
  exact scalar_eq_div 32 13906237426 1000000000000 15625000000 6953118713 (by decide +kernel) (by decide +kernel) freq019_cross
theorem freq019_negative : -rhoF 19 = (-6953118713 / 15625000000 : ℚ) :=
  signed_div freq019_coefficient
theorem freq019_left_shift : (1 / 2 : ℚ) + (20 : ℚ) / 32 = (9 / 8 : ℚ) :=
  (half_shift 20).trans (shift_eq_div 16 20 9 8 (by decide +kernel) (by decide +kernel))
theorem freq019_right_shift : (1 / 2 : ℚ) + (19 : ℚ) / 32 = (35 / 32 : ℚ) :=
  (half_shift 19).trans (shift_eq_div 16 19 35 32 (by decide +kernel) (by decide +kernel))
theorem freq019_pair : ([(-rhoF 19, 1 / 2 + ((19 + 1 : ℕ) : ℚ) / 32), (rhoF 19, 1 / 2 + (19 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-6953118713 / 15625000000 : ℚ), (9 / 8 : ℚ)), ((6953118713 / 15625000000 : ℚ), (35 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq019_negative freq019_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq019_coefficient freq019_right_shift) rfl)

theorem freq020_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 20 0 = (13376883297 : ℕ) := by decide +kernel
theorem freq020_cross : (32 : ℤ) * 13376883297 * 31250000000 = 13376883297 * 1000000000000 := by decide +kernel
theorem freq020_coefficient : rhoF 20 = (13376883297 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq020_mass]
  exact scalar_eq_div 32 13376883297 1000000000000 31250000000 13376883297 (by decide +kernel) (by decide +kernel) freq020_cross
theorem freq020_negative : -rhoF 20 = (-13376883297 / 31250000000 : ℚ) :=
  signed_div freq020_coefficient
theorem freq020_left_shift : (1 / 2 : ℚ) + (21 : ℚ) / 32 = (37 / 32 : ℚ) :=
  (half_shift 21).trans (shift_eq_div 16 21 37 32 (by decide +kernel) (by decide +kernel))
theorem freq020_right_shift : (1 / 2 : ℚ) + (20 : ℚ) / 32 = (9 / 8 : ℚ) :=
  (half_shift 20).trans (shift_eq_div 16 20 9 8 (by decide +kernel) (by decide +kernel))
theorem freq020_pair : ([(-rhoF 20, 1 / 2 + ((20 + 1 : ℕ) : ℚ) / 32), (rhoF 20, 1 / 2 + (20 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-13376883297 / 31250000000 : ℚ), (37 / 32 : ℚ)), ((13376883297 / 31250000000 : ℚ), (9 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq020_negative freq020_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq020_coefficient freq020_right_shift) rfl)

theorem freq021_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 21 0 = (12889925894 : ℕ) := by decide +kernel
theorem freq021_cross : (32 : ℤ) * 12889925894 * 15625000000 = 6444962947 * 1000000000000 := by decide +kernel
theorem freq021_coefficient : rhoF 21 = (6444962947 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq021_mass]
  exact scalar_eq_div 32 12889925894 1000000000000 15625000000 6444962947 (by decide +kernel) (by decide +kernel) freq021_cross
theorem freq021_negative : -rhoF 21 = (-6444962947 / 15625000000 : ℚ) :=
  signed_div freq021_coefficient
theorem freq021_left_shift : (1 / 2 : ℚ) + (22 : ℚ) / 32 = (19 / 16 : ℚ) :=
  (half_shift 22).trans (shift_eq_div 16 22 19 16 (by decide +kernel) (by decide +kernel))
theorem freq021_right_shift : (1 / 2 : ℚ) + (21 : ℚ) / 32 = (37 / 32 : ℚ) :=
  (half_shift 21).trans (shift_eq_div 16 21 37 32 (by decide +kernel) (by decide +kernel))
theorem freq021_pair : ([(-rhoF 21, 1 / 2 + ((21 + 1 : ℕ) : ℚ) / 32), (rhoF 21, 1 / 2 + (21 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-6444962947 / 15625000000 : ℚ), (19 / 16 : ℚ)), ((6444962947 / 15625000000 : ℚ), (37 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq021_negative freq021_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq021_coefficient freq021_right_shift) rfl)

theorem freq022_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 22 0 = (12439646139 : ℕ) := by decide +kernel
theorem freq022_cross : (32 : ℤ) * 12439646139 * 31250000000 = 12439646139 * 1000000000000 := by decide +kernel
theorem freq022_coefficient : rhoF 22 = (12439646139 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq022_mass]
  exact scalar_eq_div 32 12439646139 1000000000000 31250000000 12439646139 (by decide +kernel) (by decide +kernel) freq022_cross
theorem freq022_negative : -rhoF 22 = (-12439646139 / 31250000000 : ℚ) :=
  signed_div freq022_coefficient
theorem freq022_left_shift : (1 / 2 : ℚ) + (23 : ℚ) / 32 = (39 / 32 : ℚ) :=
  (half_shift 23).trans (shift_eq_div 16 23 39 32 (by decide +kernel) (by decide +kernel))
theorem freq022_right_shift : (1 / 2 : ℚ) + (22 : ℚ) / 32 = (19 / 16 : ℚ) :=
  (half_shift 22).trans (shift_eq_div 16 22 19 16 (by decide +kernel) (by decide +kernel))
theorem freq022_pair : ([(-rhoF 22, 1 / 2 + ((22 + 1 : ℕ) : ℚ) / 32), (rhoF 22, 1 / 2 + (22 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-12439646139 / 31250000000 : ℚ), (39 / 32 : ℚ)), ((12439646139 / 31250000000 : ℚ), (19 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq022_negative freq022_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq022_coefficient freq022_right_shift) rfl)

theorem freq023_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 23 0 = (12021529504 : ℕ) := by decide +kernel
theorem freq023_cross : (32 : ℤ) * 12021529504 * 976562500 = 375672797 * 1000000000000 := by decide +kernel
theorem freq023_coefficient : rhoF 23 = (375672797 / 976562500 : ℚ) := by
  unfold rhoF
  rw [freq023_mass]
  exact scalar_eq_div 32 12021529504 1000000000000 976562500 375672797 (by decide +kernel) (by decide +kernel) freq023_cross
theorem freq023_negative : -rhoF 23 = (-375672797 / 976562500 : ℚ) :=
  signed_div freq023_coefficient
theorem freq023_left_shift : (1 / 2 : ℚ) + (24 : ℚ) / 32 = (5 / 4 : ℚ) :=
  (half_shift 24).trans (shift_eq_div 16 24 5 4 (by decide +kernel) (by decide +kernel))
theorem freq023_right_shift : (1 / 2 : ℚ) + (23 : ℚ) / 32 = (39 / 32 : ℚ) :=
  (half_shift 23).trans (shift_eq_div 16 23 39 32 (by decide +kernel) (by decide +kernel))
theorem freq023_pair : ([(-rhoF 23, 1 / 2 + ((23 + 1 : ℕ) : ℚ) / 32), (rhoF 23, 1 / 2 + (23 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-375672797 / 976562500 : ℚ), (5 / 4 : ℚ)), ((375672797 / 976562500 : ℚ), (39 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq023_negative freq023_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq023_coefficient freq023_right_shift) rfl)

theorem freq024_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 24 0 = (11631797480 : ℕ) := by decide +kernel
theorem freq024_cross : (32 : ℤ) * 11631797480 * 781250000 = 290794937 * 1000000000000 := by decide +kernel
theorem freq024_coefficient : rhoF 24 = (290794937 / 781250000 : ℚ) := by
  unfold rhoF
  rw [freq024_mass]
  exact scalar_eq_div 32 11631797480 1000000000000 781250000 290794937 (by decide +kernel) (by decide +kernel) freq024_cross
theorem freq024_negative : -rhoF 24 = (-290794937 / 781250000 : ℚ) :=
  signed_div freq024_coefficient
theorem freq024_left_shift : (1 / 2 : ℚ) + (25 : ℚ) / 32 = (41 / 32 : ℚ) :=
  (half_shift 25).trans (shift_eq_div 16 25 41 32 (by decide +kernel) (by decide +kernel))
theorem freq024_right_shift : (1 / 2 : ℚ) + (24 : ℚ) / 32 = (5 / 4 : ℚ) :=
  (half_shift 24).trans (shift_eq_div 16 24 5 4 (by decide +kernel) (by decide +kernel))
theorem freq024_pair : ([(-rhoF 24, 1 / 2 + ((24 + 1 : ℕ) : ℚ) / 32), (rhoF 24, 1 / 2 + (24 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-290794937 / 781250000 : ℚ), (41 / 32 : ℚ)), ((290794937 / 781250000 : ℚ), (5 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq024_negative freq024_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq024_coefficient freq024_right_shift) rfl)

theorem freq025_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 25 0 = (11267344340 : ℕ) := by decide +kernel
theorem freq025_cross : (32 : ℤ) * 11267344340 * 1562500000 = 563367217 * 1000000000000 := by decide +kernel
theorem freq025_coefficient : rhoF 25 = (563367217 / 1562500000 : ℚ) := by
  unfold rhoF
  rw [freq025_mass]
  exact scalar_eq_div 32 11267344340 1000000000000 1562500000 563367217 (by decide +kernel) (by decide +kernel) freq025_cross
theorem freq025_negative : -rhoF 25 = (-563367217 / 1562500000 : ℚ) :=
  signed_div freq025_coefficient
theorem freq025_left_shift : (1 / 2 : ℚ) + (26 : ℚ) / 32 = (21 / 16 : ℚ) :=
  (half_shift 26).trans (shift_eq_div 16 26 21 16 (by decide +kernel) (by decide +kernel))
theorem freq025_right_shift : (1 / 2 : ℚ) + (25 : ℚ) / 32 = (41 / 32 : ℚ) :=
  (half_shift 25).trans (shift_eq_div 16 25 41 32 (by decide +kernel) (by decide +kernel))
theorem freq025_pair : ([(-rhoF 25, 1 / 2 + ((25 + 1 : ℕ) : ℚ) / 32), (rhoF 25, 1 / 2 + (25 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-563367217 / 1562500000 : ℚ), (21 / 16 : ℚ)), ((563367217 / 1562500000 : ℚ), (41 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq025_negative freq025_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq025_coefficient freq025_right_shift) rfl)

theorem freq026_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 26 0 = (10925183341 : ℕ) := by decide +kernel
theorem freq026_cross : (32 : ℤ) * 10925183341 * 31250000000 = 10925183341 * 1000000000000 := by decide +kernel
theorem freq026_coefficient : rhoF 26 = (10925183341 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq026_mass]
  exact scalar_eq_div 32 10925183341 1000000000000 31250000000 10925183341 (by decide +kernel) (by decide +kernel) freq026_cross
theorem freq026_negative : -rhoF 26 = (-10925183341 / 31250000000 : ℚ) :=
  signed_div freq026_coefficient
theorem freq026_left_shift : (1 / 2 : ℚ) + (27 : ℚ) / 32 = (43 / 32 : ℚ) :=
  (half_shift 27).trans (shift_eq_div 16 27 43 32 (by decide +kernel) (by decide +kernel))
theorem freq026_right_shift : (1 / 2 : ℚ) + (26 : ℚ) / 32 = (21 / 16 : ℚ) :=
  (half_shift 26).trans (shift_eq_div 16 26 21 16 (by decide +kernel) (by decide +kernel))
theorem freq026_pair : ([(-rhoF 26, 1 / 2 + ((26 + 1 : ℕ) : ℚ) / 32), (rhoF 26, 1 / 2 + (26 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-10925183341 / 31250000000 : ℚ), (43 / 32 : ℚ)), ((10925183341 / 31250000000 : ℚ), (21 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq026_negative freq026_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq026_coefficient freq026_right_shift) rfl)

theorem freq027_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 27 0 = (10603331153 : ℕ) := by decide +kernel
theorem freq027_cross : (32 : ℤ) * 10603331153 * 31250000000 = 10603331153 * 1000000000000 := by decide +kernel
theorem freq027_coefficient : rhoF 27 = (10603331153 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq027_mass]
  exact scalar_eq_div 32 10603331153 1000000000000 31250000000 10603331153 (by decide +kernel) (by decide +kernel) freq027_cross
theorem freq027_negative : -rhoF 27 = (-10603331153 / 31250000000 : ℚ) :=
  signed_div freq027_coefficient
theorem freq027_left_shift : (1 / 2 : ℚ) + (28 : ℚ) / 32 = (11 / 8 : ℚ) :=
  (half_shift 28).trans (shift_eq_div 16 28 11 8 (by decide +kernel) (by decide +kernel))
theorem freq027_right_shift : (1 / 2 : ℚ) + (27 : ℚ) / 32 = (43 / 32 : ℚ) :=
  (half_shift 27).trans (shift_eq_div 16 27 43 32 (by decide +kernel) (by decide +kernel))
theorem freq027_pair : ([(-rhoF 27, 1 / 2 + ((27 + 1 : ℕ) : ℚ) / 32), (rhoF 27, 1 / 2 + (27 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-10603331153 / 31250000000 : ℚ), (11 / 8 : ℚ)), ((10603331153 / 31250000000 : ℚ), (43 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq027_negative freq027_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq027_coefficient freq027_right_shift) rfl)

theorem freq028_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 28 0 = (10299833703 : ℕ) := by decide +kernel
theorem freq028_cross : (32 : ℤ) * 10299833703 * 31250000000 = 10299833703 * 1000000000000 := by decide +kernel
theorem freq028_coefficient : rhoF 28 = (10299833703 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq028_mass]
  exact scalar_eq_div 32 10299833703 1000000000000 31250000000 10299833703 (by decide +kernel) (by decide +kernel) freq028_cross
theorem freq028_negative : -rhoF 28 = (-10299833703 / 31250000000 : ℚ) :=
  signed_div freq028_coefficient
theorem freq028_left_shift : (1 / 2 : ℚ) + (29 : ℚ) / 32 = (45 / 32 : ℚ) :=
  (half_shift 29).trans (shift_eq_div 16 29 45 32 (by decide +kernel) (by decide +kernel))
theorem freq028_right_shift : (1 / 2 : ℚ) + (28 : ℚ) / 32 = (11 / 8 : ℚ) :=
  (half_shift 28).trans (shift_eq_div 16 28 11 8 (by decide +kernel) (by decide +kernel))
theorem freq028_pair : ([(-rhoF 28, 1 / 2 + ((28 + 1 : ℕ) : ℚ) / 32), (rhoF 28, 1 / 2 + (28 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-10299833703 / 31250000000 : ℚ), (45 / 32 : ℚ)), ((10299833703 / 31250000000 : ℚ), (11 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq028_negative freq028_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq028_coefficient freq028_right_shift) rfl)

theorem freq029_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 29 0 = (10012805771 : ℕ) := by decide +kernel
theorem freq029_cross : (32 : ℤ) * 10012805771 * 31250000000 = 10012805771 * 1000000000000 := by decide +kernel
theorem freq029_coefficient : rhoF 29 = (10012805771 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq029_mass]
  exact scalar_eq_div 32 10012805771 1000000000000 31250000000 10012805771 (by decide +kernel) (by decide +kernel) freq029_cross
theorem freq029_negative : -rhoF 29 = (-10012805771 / 31250000000 : ℚ) :=
  signed_div freq029_coefficient
theorem freq029_left_shift : (1 / 2 : ℚ) + (30 : ℚ) / 32 = (23 / 16 : ℚ) :=
  (half_shift 30).trans (shift_eq_div 16 30 23 16 (by decide +kernel) (by decide +kernel))
theorem freq029_right_shift : (1 / 2 : ℚ) + (29 : ℚ) / 32 = (45 / 32 : ℚ) :=
  (half_shift 29).trans (shift_eq_div 16 29 45 32 (by decide +kernel) (by decide +kernel))
theorem freq029_pair : ([(-rhoF 29, 1 / 2 + ((29 + 1 : ℕ) : ℚ) / 32), (rhoF 29, 1 / 2 + (29 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-10012805771 / 31250000000 : ℚ), (23 / 16 : ℚ)), ((10012805771 / 31250000000 : ℚ), (45 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq029_negative freq029_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq029_coefficient freq029_right_shift) rfl)

theorem freq030_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 30 0 = (9740939121 : ℕ) := by decide +kernel
theorem freq030_cross : (32 : ℤ) * 9740939121 * 31250000000 = 9740939121 * 1000000000000 := by decide +kernel
theorem freq030_coefficient : rhoF 30 = (9740939121 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq030_mass]
  exact scalar_eq_div 32 9740939121 1000000000000 31250000000 9740939121 (by decide +kernel) (by decide +kernel) freq030_cross
theorem freq030_negative : -rhoF 30 = (-9740939121 / 31250000000 : ℚ) :=
  signed_div freq030_coefficient
theorem freq030_left_shift : (1 / 2 : ℚ) + (31 : ℚ) / 32 = (47 / 32 : ℚ) :=
  (half_shift 31).trans (shift_eq_div 16 31 47 32 (by decide +kernel) (by decide +kernel))
theorem freq030_right_shift : (1 / 2 : ℚ) + (30 : ℚ) / 32 = (23 / 16 : ℚ) :=
  (half_shift 30).trans (shift_eq_div 16 30 23 16 (by decide +kernel) (by decide +kernel))
theorem freq030_pair : ([(-rhoF 30, 1 / 2 + ((30 + 1 : ℕ) : ℚ) / 32), (rhoF 30, 1 / 2 + (30 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-9740939121 / 31250000000 : ℚ), (47 / 32 : ℚ)), ((9740939121 / 31250000000 : ℚ), (23 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq030_negative freq030_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq030_coefficient freq030_right_shift) rfl)

theorem freq031_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 31 0 = (9482773816 : ℕ) := by decide +kernel
theorem freq031_cross : (32 : ℤ) * 9482773816 * 3906250000 = 1185346727 * 1000000000000 := by decide +kernel
theorem freq031_coefficient : rhoF 31 = (1185346727 / 3906250000 : ℚ) := by
  unfold rhoF
  rw [freq031_mass]
  exact scalar_eq_div 32 9482773816 1000000000000 3906250000 1185346727 (by decide +kernel) (by decide +kernel) freq031_cross
theorem freq031_negative : -rhoF 31 = (-1185346727 / 3906250000 : ℚ) :=
  signed_div freq031_coefficient
theorem freq031_left_shift : (1 / 2 : ℚ) + (32 : ℚ) / 32 = (3 / 2 : ℚ) :=
  (half_shift 32).trans (shift_eq_div 16 32 3 2 (by decide +kernel) (by decide +kernel))
theorem freq031_right_shift : (1 / 2 : ℚ) + (31 : ℚ) / 32 = (47 / 32 : ℚ) :=
  (half_shift 31).trans (shift_eq_div 16 31 47 32 (by decide +kernel) (by decide +kernel))
theorem freq031_pair : ([(-rhoF 31, 1 / 2 + ((31 + 1 : ℕ) : ℚ) / 32), (rhoF 31, 1 / 2 + (31 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1185346727 / 3906250000 : ℚ), (3 / 2 : ℚ)), ((1185346727 / 3906250000 : ℚ), (47 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq031_negative freq031_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq031_coefficient freq031_right_shift) rfl)

theorem freq032_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 32 0 = (9237355288 : ℕ) := by decide +kernel
theorem freq032_cross : (32 : ℤ) * 9237355288 * 3906250000 = 1154669411 * 1000000000000 := by decide +kernel
theorem freq032_coefficient : rhoF 32 = (1154669411 / 3906250000 : ℚ) := by
  unfold rhoF
  rw [freq032_mass]
  exact scalar_eq_div 32 9237355288 1000000000000 3906250000 1154669411 (by decide +kernel) (by decide +kernel) freq032_cross
theorem freq032_negative : -rhoF 32 = (-1154669411 / 3906250000 : ℚ) :=
  signed_div freq032_coefficient
theorem freq032_left_shift : (1 / 2 : ℚ) + (33 : ℚ) / 32 = (49 / 32 : ℚ) :=
  (half_shift 33).trans (shift_eq_div 16 33 49 32 (by decide +kernel) (by decide +kernel))
theorem freq032_right_shift : (1 / 2 : ℚ) + (32 : ℚ) / 32 = (3 / 2 : ℚ) :=
  (half_shift 32).trans (shift_eq_div 16 32 3 2 (by decide +kernel) (by decide +kernel))
theorem freq032_pair : ([(-rhoF 32, 1 / 2 + ((32 + 1 : ℕ) : ℚ) / 32), (rhoF 32, 1 / 2 + (32 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1154669411 / 3906250000 : ℚ), (49 / 32 : ℚ)), ((1154669411 / 3906250000 : ℚ), (3 / 2 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq032_negative freq032_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq032_coefficient freq032_right_shift) rfl)

theorem freq033_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 33 0 = (9003250690 : ℕ) := by decide +kernel
theorem freq033_cross : (32 : ℤ) * 9003250690 * 3125000000 = 900325069 * 1000000000000 := by decide +kernel
theorem freq033_coefficient : rhoF 33 = (900325069 / 3125000000 : ℚ) := by
  unfold rhoF
  rw [freq033_mass]
  exact scalar_eq_div 32 9003250690 1000000000000 3125000000 900325069 (by decide +kernel) (by decide +kernel) freq033_cross
theorem freq033_negative : -rhoF 33 = (-900325069 / 3125000000 : ℚ) :=
  signed_div freq033_coefficient
theorem freq033_left_shift : (1 / 2 : ℚ) + (34 : ℚ) / 32 = (25 / 16 : ℚ) :=
  (half_shift 34).trans (shift_eq_div 16 34 25 16 (by decide +kernel) (by decide +kernel))
theorem freq033_right_shift : (1 / 2 : ℚ) + (33 : ℚ) / 32 = (49 / 32 : ℚ) :=
  (half_shift 33).trans (shift_eq_div 16 33 49 32 (by decide +kernel) (by decide +kernel))
theorem freq033_pair : ([(-rhoF 33, 1 / 2 + ((33 + 1 : ℕ) : ℚ) / 32), (rhoF 33, 1 / 2 + (33 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-900325069 / 3125000000 : ℚ), (25 / 16 : ℚ)), ((900325069 / 3125000000 : ℚ), (49 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq033_negative freq033_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq033_coefficient freq033_right_shift) rfl)

theorem freq034_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 34 0 = (8779962752 : ℕ) := by decide +kernel
theorem freq034_cross : (32 : ℤ) * 8779962752 * 244140625 = 68593459 * 1000000000000 := by decide +kernel
theorem freq034_coefficient : rhoF 34 = (68593459 / 244140625 : ℚ) := by
  unfold rhoF
  rw [freq034_mass]
  exact scalar_eq_div 32 8779962752 1000000000000 244140625 68593459 (by decide +kernel) (by decide +kernel) freq034_cross
theorem freq034_negative : -rhoF 34 = (-68593459 / 244140625 : ℚ) :=
  signed_div freq034_coefficient
theorem freq034_left_shift : (1 / 2 : ℚ) + (35 : ℚ) / 32 = (51 / 32 : ℚ) :=
  (half_shift 35).trans (shift_eq_div 16 35 51 32 (by decide +kernel) (by decide +kernel))
theorem freq034_right_shift : (1 / 2 : ℚ) + (34 : ℚ) / 32 = (25 / 16 : ℚ) :=
  (half_shift 34).trans (shift_eq_div 16 34 25 16 (by decide +kernel) (by decide +kernel))
theorem freq034_pair : ([(-rhoF 34, 1 / 2 + ((34 + 1 : ℕ) : ℚ) / 32), (rhoF 34, 1 / 2 + (34 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-68593459 / 244140625 : ℚ), (51 / 32 : ℚ)), ((68593459 / 244140625 : ℚ), (25 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq034_negative freq034_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq034_coefficient freq034_right_shift) rfl)

theorem freq035_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 35 0 = (8566513061 : ℕ) := by decide +kernel
theorem freq035_cross : (32 : ℤ) * 8566513061 * 31250000000 = 8566513061 * 1000000000000 := by decide +kernel
theorem freq035_coefficient : rhoF 35 = (8566513061 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq035_mass]
  exact scalar_eq_div 32 8566513061 1000000000000 31250000000 8566513061 (by decide +kernel) (by decide +kernel) freq035_cross
theorem freq035_negative : -rhoF 35 = (-8566513061 / 31250000000 : ℚ) :=
  signed_div freq035_coefficient
theorem freq035_left_shift : (1 / 2 : ℚ) + (36 : ℚ) / 32 = (13 / 8 : ℚ) :=
  (half_shift 36).trans (shift_eq_div 16 36 13 8 (by decide +kernel) (by decide +kernel))
theorem freq035_right_shift : (1 / 2 : ℚ) + (35 : ℚ) / 32 = (51 / 32 : ℚ) :=
  (half_shift 35).trans (shift_eq_div 16 35 51 32 (by decide +kernel) (by decide +kernel))
theorem freq035_pair : ([(-rhoF 35, 1 / 2 + ((35 + 1 : ℕ) : ℚ) / 32), (rhoF 35, 1 / 2 + (35 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-8566513061 / 31250000000 : ℚ), (13 / 8 : ℚ)), ((8566513061 / 31250000000 : ℚ), (51 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq035_negative freq035_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq035_coefficient freq035_right_shift) rfl)

theorem freq036_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 36 0 = (8362328703 : ℕ) := by decide +kernel
theorem freq036_cross : (32 : ℤ) * 8362328703 * 31250000000 = 8362328703 * 1000000000000 := by decide +kernel
theorem freq036_coefficient : rhoF 36 = (8362328703 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq036_mass]
  exact scalar_eq_div 32 8362328703 1000000000000 31250000000 8362328703 (by decide +kernel) (by decide +kernel) freq036_cross
theorem freq036_negative : -rhoF 36 = (-8362328703 / 31250000000 : ℚ) :=
  signed_div freq036_coefficient
theorem freq036_left_shift : (1 / 2 : ℚ) + (37 : ℚ) / 32 = (53 / 32 : ℚ) :=
  (half_shift 37).trans (shift_eq_div 16 37 53 32 (by decide +kernel) (by decide +kernel))
theorem freq036_right_shift : (1 / 2 : ℚ) + (36 : ℚ) / 32 = (13 / 8 : ℚ) :=
  (half_shift 36).trans (shift_eq_div 16 36 13 8 (by decide +kernel) (by decide +kernel))
theorem freq036_pair : ([(-rhoF 36, 1 / 2 + ((36 + 1 : ℕ) : ℚ) / 32), (rhoF 36, 1 / 2 + (36 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-8362328703 / 31250000000 : ℚ), (53 / 32 : ℚ)), ((8362328703 / 31250000000 : ℚ), (13 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq036_negative freq036_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq036_coefficient freq036_right_shift) rfl)

theorem freq037_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 37 0 = (8166564384 : ℕ) := by decide +kernel
theorem freq037_cross : (32 : ℤ) * 8166564384 * 976562500 = 255205137 * 1000000000000 := by decide +kernel
theorem freq037_coefficient : rhoF 37 = (255205137 / 976562500 : ℚ) := by
  unfold rhoF
  rw [freq037_mass]
  exact scalar_eq_div 32 8166564384 1000000000000 976562500 255205137 (by decide +kernel) (by decide +kernel) freq037_cross
theorem freq037_negative : -rhoF 37 = (-255205137 / 976562500 : ℚ) :=
  signed_div freq037_coefficient
theorem freq037_left_shift : (1 / 2 : ℚ) + (38 : ℚ) / 32 = (27 / 16 : ℚ) :=
  (half_shift 38).trans (shift_eq_div 16 38 27 16 (by decide +kernel) (by decide +kernel))
theorem freq037_right_shift : (1 / 2 : ℚ) + (37 : ℚ) / 32 = (53 / 32 : ℚ) :=
  (half_shift 37).trans (shift_eq_div 16 37 53 32 (by decide +kernel) (by decide +kernel))
theorem freq037_pair : ([(-rhoF 37, 1 / 2 + ((37 + 1 : ℕ) : ℚ) / 32), (rhoF 37, 1 / 2 + (37 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-255205137 / 976562500 : ℚ), (27 / 16 : ℚ)), ((255205137 / 976562500 : ℚ), (53 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq037_negative freq037_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq037_coefficient freq037_right_shift) rfl)

theorem freq038_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 38 0 = (7978644017 : ℕ) := by decide +kernel
theorem freq038_cross : (32 : ℤ) * 7978644017 * 31250000000 = 7978644017 * 1000000000000 := by decide +kernel
theorem freq038_coefficient : rhoF 38 = (7978644017 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq038_mass]
  exact scalar_eq_div 32 7978644017 1000000000000 31250000000 7978644017 (by decide +kernel) (by decide +kernel) freq038_cross
theorem freq038_negative : -rhoF 38 = (-7978644017 / 31250000000 : ℚ) :=
  signed_div freq038_coefficient
theorem freq038_left_shift : (1 / 2 : ℚ) + (39 : ℚ) / 32 = (55 / 32 : ℚ) :=
  (half_shift 39).trans (shift_eq_div 16 39 55 32 (by decide +kernel) (by decide +kernel))
theorem freq038_right_shift : (1 / 2 : ℚ) + (38 : ℚ) / 32 = (27 / 16 : ℚ) :=
  (half_shift 38).trans (shift_eq_div 16 38 27 16 (by decide +kernel) (by decide +kernel))
theorem freq038_pair : ([(-rhoF 38, 1 / 2 + ((38 + 1 : ℕ) : ℚ) / 32), (rhoF 38, 1 / 2 + (38 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-7978644017 / 31250000000 : ℚ), (55 / 32 : ℚ)), ((7978644017 / 31250000000 : ℚ), (27 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq038_negative freq038_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq038_coefficient freq038_right_shift) rfl)

theorem freq039_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 39 0 = (7798269266 : ℕ) := by decide +kernel
theorem freq039_cross : (32 : ℤ) * 7798269266 * 15625000000 = 3899134633 * 1000000000000 := by decide +kernel
theorem freq039_coefficient : rhoF 39 = (3899134633 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq039_mass]
  exact scalar_eq_div 32 7798269266 1000000000000 15625000000 3899134633 (by decide +kernel) (by decide +kernel) freq039_cross
theorem freq039_negative : -rhoF 39 = (-3899134633 / 15625000000 : ℚ) :=
  signed_div freq039_coefficient
theorem freq039_left_shift : (1 / 2 : ℚ) + (40 : ℚ) / 32 = (7 / 4 : ℚ) :=
  (half_shift 40).trans (shift_eq_div 16 40 7 4 (by decide +kernel) (by decide +kernel))
theorem freq039_right_shift : (1 / 2 : ℚ) + (39 : ℚ) / 32 = (55 / 32 : ℚ) :=
  (half_shift 39).trans (shift_eq_div 16 39 55 32 (by decide +kernel) (by decide +kernel))
theorem freq039_pair : ([(-rhoF 39, 1 / 2 + ((39 + 1 : ℕ) : ℚ) / 32), (rhoF 39, 1 / 2 + (39 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3899134633 / 15625000000 : ℚ), (7 / 4 : ℚ)), ((3899134633 / 15625000000 : ℚ), (55 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq039_negative freq039_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq039_coefficient freq039_right_shift) rfl)

theorem freq040_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 40 0 = (7624654059 : ℕ) := by decide +kernel
theorem freq040_cross : (32 : ℤ) * 7624654059 * 31250000000 = 7624654059 * 1000000000000 := by decide +kernel
theorem freq040_coefficient : rhoF 40 = (7624654059 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq040_mass]
  exact scalar_eq_div 32 7624654059 1000000000000 31250000000 7624654059 (by decide +kernel) (by decide +kernel) freq040_cross
theorem freq040_negative : -rhoF 40 = (-7624654059 / 31250000000 : ℚ) :=
  signed_div freq040_coefficient
theorem freq040_left_shift : (1 / 2 : ℚ) + (41 : ℚ) / 32 = (57 / 32 : ℚ) :=
  (half_shift 41).trans (shift_eq_div 16 41 57 32 (by decide +kernel) (by decide +kernel))
theorem freq040_right_shift : (1 / 2 : ℚ) + (40 : ℚ) / 32 = (7 / 4 : ℚ) :=
  (half_shift 40).trans (shift_eq_div 16 40 7 4 (by decide +kernel) (by decide +kernel))
theorem freq040_pair : ([(-rhoF 40, 1 / 2 + ((40 + 1 : ℕ) : ℚ) / 32), (rhoF 40, 1 / 2 + (40 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-7624654059 / 31250000000 : ℚ), (57 / 32 : ℚ)), ((7624654059 / 31250000000 : ℚ), (7 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq040_negative freq040_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq040_coefficient freq040_right_shift) rfl)

theorem freq041_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 41 0 = (7457436163 : ℕ) := by decide +kernel
theorem freq041_cross : (32 : ℤ) * 7457436163 * 31250000000 = 7457436163 * 1000000000000 := by decide +kernel
theorem freq041_coefficient : rhoF 41 = (7457436163 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq041_mass]
  exact scalar_eq_div 32 7457436163 1000000000000 31250000000 7457436163 (by decide +kernel) (by decide +kernel) freq041_cross
theorem freq041_negative : -rhoF 41 = (-7457436163 / 31250000000 : ℚ) :=
  signed_div freq041_coefficient
theorem freq041_left_shift : (1 / 2 : ℚ) + (42 : ℚ) / 32 = (29 / 16 : ℚ) :=
  (half_shift 42).trans (shift_eq_div 16 42 29 16 (by decide +kernel) (by decide +kernel))
theorem freq041_right_shift : (1 / 2 : ℚ) + (41 : ℚ) / 32 = (57 / 32 : ℚ) :=
  (half_shift 41).trans (shift_eq_div 16 41 57 32 (by decide +kernel) (by decide +kernel))
theorem freq041_pair : ([(-rhoF 41, 1 / 2 + ((41 + 1 : ℕ) : ℚ) / 32), (rhoF 41, 1 / 2 + (41 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-7457436163 / 31250000000 : ℚ), (29 / 16 : ℚ)), ((7457436163 / 31250000000 : ℚ), (57 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq041_negative freq041_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq041_coefficient freq041_right_shift) rfl)

theorem freq042_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 42 0 = (7296228775 : ℕ) := by decide +kernel
theorem freq042_cross : (32 : ℤ) * 7296228775 * 1250000000 = 291849151 * 1000000000000 := by decide +kernel
theorem freq042_coefficient : rhoF 42 = (291849151 / 1250000000 : ℚ) := by
  unfold rhoF
  rw [freq042_mass]
  exact scalar_eq_div 32 7296228775 1000000000000 1250000000 291849151 (by decide +kernel) (by decide +kernel) freq042_cross
theorem freq042_negative : -rhoF 42 = (-291849151 / 1250000000 : ℚ) :=
  signed_div freq042_coefficient
theorem freq042_left_shift : (1 / 2 : ℚ) + (43 : ℚ) / 32 = (59 / 32 : ℚ) :=
  (half_shift 43).trans (shift_eq_div 16 43 59 32 (by decide +kernel) (by decide +kernel))
theorem freq042_right_shift : (1 / 2 : ℚ) + (42 : ℚ) / 32 = (29 / 16 : ℚ) :=
  (half_shift 42).trans (shift_eq_div 16 42 29 16 (by decide +kernel) (by decide +kernel))
theorem freq042_pair : ([(-rhoF 42, 1 / 2 + ((42 + 1 : ℕ) : ℚ) / 32), (rhoF 42, 1 / 2 + (42 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-291849151 / 1250000000 : ℚ), (59 / 32 : ℚ)), ((291849151 / 1250000000 : ℚ), (29 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq042_negative freq042_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq042_coefficient freq042_right_shift) rfl)

theorem freq043_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 43 0 = (7140755089 : ℕ) := by decide +kernel
theorem freq043_cross : (32 : ℤ) * 7140755089 * 31250000000 = 7140755089 * 1000000000000 := by decide +kernel
theorem freq043_coefficient : rhoF 43 = (7140755089 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq043_mass]
  exact scalar_eq_div 32 7140755089 1000000000000 31250000000 7140755089 (by decide +kernel) (by decide +kernel) freq043_cross
theorem freq043_negative : -rhoF 43 = (-7140755089 / 31250000000 : ℚ) :=
  signed_div freq043_coefficient
theorem freq043_left_shift : (1 / 2 : ℚ) + (44 : ℚ) / 32 = (15 / 8 : ℚ) :=
  (half_shift 44).trans (shift_eq_div 16 44 15 8 (by decide +kernel) (by decide +kernel))
theorem freq043_right_shift : (1 / 2 : ℚ) + (43 : ℚ) / 32 = (59 / 32 : ℚ) :=
  (half_shift 43).trans (shift_eq_div 16 43 59 32 (by decide +kernel) (by decide +kernel))
theorem freq043_pair : ([(-rhoF 43, 1 / 2 + ((43 + 1 : ℕ) : ℚ) / 32), (rhoF 43, 1 / 2 + (43 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-7140755089 / 31250000000 : ℚ), (15 / 8 : ℚ)), ((7140755089 / 31250000000 : ℚ), (59 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq043_negative freq043_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq043_coefficient freq043_right_shift) rfl)

theorem freq044_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 44 0 = (6990675375 : ℕ) := by decide +kernel
theorem freq044_cross : (32 : ℤ) * 6990675375 * 250000000 = 55925403 * 1000000000000 := by decide +kernel
theorem freq044_coefficient : rhoF 44 = (55925403 / 250000000 : ℚ) := by
  unfold rhoF
  rw [freq044_mass]
  exact scalar_eq_div 32 6990675375 1000000000000 250000000 55925403 (by decide +kernel) (by decide +kernel) freq044_cross
theorem freq044_negative : -rhoF 44 = (-55925403 / 250000000 : ℚ) :=
  signed_div freq044_coefficient
theorem freq044_left_shift : (1 / 2 : ℚ) + (45 : ℚ) / 32 = (61 / 32 : ℚ) :=
  (half_shift 45).trans (shift_eq_div 16 45 61 32 (by decide +kernel) (by decide +kernel))
theorem freq044_right_shift : (1 / 2 : ℚ) + (44 : ℚ) / 32 = (15 / 8 : ℚ) :=
  (half_shift 44).trans (shift_eq_div 16 44 15 8 (by decide +kernel) (by decide +kernel))
theorem freq044_pair : ([(-rhoF 44, 1 / 2 + ((44 + 1 : ℕ) : ℚ) / 32), (rhoF 44, 1 / 2 + (44 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-55925403 / 250000000 : ℚ), (61 / 32 : ℚ)), ((55925403 / 250000000 : ℚ), (15 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq044_negative freq044_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq044_coefficient freq044_right_shift) rfl)

theorem freq045_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 45 0 = (6845503299 : ℕ) := by decide +kernel
theorem freq045_cross : (32 : ℤ) * 6845503299 * 31250000000 = 6845503299 * 1000000000000 := by decide +kernel
theorem freq045_coefficient : rhoF 45 = (6845503299 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq045_mass]
  exact scalar_eq_div 32 6845503299 1000000000000 31250000000 6845503299 (by decide +kernel) (by decide +kernel) freq045_cross
theorem freq045_negative : -rhoF 45 = (-6845503299 / 31250000000 : ℚ) :=
  signed_div freq045_coefficient
theorem freq045_left_shift : (1 / 2 : ℚ) + (46 : ℚ) / 32 = (31 / 16 : ℚ) :=
  (half_shift 46).trans (shift_eq_div 16 46 31 16 (by decide +kernel) (by decide +kernel))
theorem freq045_right_shift : (1 / 2 : ℚ) + (45 : ℚ) / 32 = (61 / 32 : ℚ) :=
  (half_shift 45).trans (shift_eq_div 16 45 61 32 (by decide +kernel) (by decide +kernel))
theorem freq045_pair : ([(-rhoF 45, 1 / 2 + ((45 + 1 : ℕ) : ℚ) / 32), (rhoF 45, 1 / 2 + (45 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-6845503299 / 31250000000 : ℚ), (31 / 16 : ℚ)), ((6845503299 / 31250000000 : ℚ), (61 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq045_negative freq045_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq045_coefficient freq045_right_shift) rfl)

theorem freq046_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 46 0 = (6704896467 : ℕ) := by decide +kernel
theorem freq046_cross : (32 : ℤ) * 6704896467 * 31250000000 = 6704896467 * 1000000000000 := by decide +kernel
theorem freq046_coefficient : rhoF 46 = (6704896467 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq046_mass]
  exact scalar_eq_div 32 6704896467 1000000000000 31250000000 6704896467 (by decide +kernel) (by decide +kernel) freq046_cross
theorem freq046_negative : -rhoF 46 = (-6704896467 / 31250000000 : ℚ) :=
  signed_div freq046_coefficient
theorem freq046_left_shift : (1 / 2 : ℚ) + (47 : ℚ) / 32 = (63 / 32 : ℚ) :=
  (half_shift 47).trans (shift_eq_div 16 47 63 32 (by decide +kernel) (by decide +kernel))
theorem freq046_right_shift : (1 / 2 : ℚ) + (46 : ℚ) / 32 = (31 / 16 : ℚ) :=
  (half_shift 46).trans (shift_eq_div 16 46 31 16 (by decide +kernel) (by decide +kernel))
theorem freq046_pair : ([(-rhoF 46, 1 / 2 + ((46 + 1 : ℕ) : ℚ) / 32), (rhoF 46, 1 / 2 + (46 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-6704896467 / 31250000000 : ℚ), (63 / 32 : ℚ)), ((6704896467 / 31250000000 : ℚ), (31 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq046_negative freq046_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq046_coefficient freq046_right_shift) rfl)

theorem freq047_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 47 0 = (6568753724 : ℕ) := by decide +kernel
theorem freq047_cross : (32 : ℤ) * 6568753724 * 7812500000 = 1642188431 * 1000000000000 := by decide +kernel
theorem freq047_coefficient : rhoF 47 = (1642188431 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq047_mass]
  exact scalar_eq_div 32 6568753724 1000000000000 7812500000 1642188431 (by decide +kernel) (by decide +kernel) freq047_cross
theorem freq047_negative : -rhoF 47 = (-1642188431 / 7812500000 : ℚ) :=
  signed_div freq047_coefficient
theorem freq047_left_shift : (1 / 2 : ℚ) + (48 : ℚ) / 32 = (2 / 1 : ℚ) :=
  (half_shift 48).trans (shift_eq_div 16 48 2 1 (by decide +kernel) (by decide +kernel))
theorem freq047_right_shift : (1 / 2 : ℚ) + (47 : ℚ) / 32 = (63 / 32 : ℚ) :=
  (half_shift 47).trans (shift_eq_div 16 47 63 32 (by decide +kernel) (by decide +kernel))
theorem freq047_pair : ([(-rhoF 47, 1 / 2 + ((47 + 1 : ℕ) : ℚ) / 32), (rhoF 47, 1 / 2 + (47 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1642188431 / 7812500000 : ℚ), (2 / 1 : ℚ)), ((1642188431 / 7812500000 : ℚ), (63 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq047_negative freq047_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq047_coefficient freq047_right_shift) rfl)

theorem freq048_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 48 0 = (6437051582 : ℕ) := by decide +kernel
theorem freq048_cross : (32 : ℤ) * 6437051582 * 15625000000 = 3218525791 * 1000000000000 := by decide +kernel
theorem freq048_coefficient : rhoF 48 = (3218525791 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq048_mass]
  exact scalar_eq_div 32 6437051582 1000000000000 15625000000 3218525791 (by decide +kernel) (by decide +kernel) freq048_cross
theorem freq048_negative : -rhoF 48 = (-3218525791 / 15625000000 : ℚ) :=
  signed_div freq048_coefficient
theorem freq048_left_shift : (1 / 2 : ℚ) + (49 : ℚ) / 32 = (65 / 32 : ℚ) :=
  (half_shift 49).trans (shift_eq_div 16 49 65 32 (by decide +kernel) (by decide +kernel))
theorem freq048_right_shift : (1 / 2 : ℚ) + (48 : ℚ) / 32 = (2 / 1 : ℚ) :=
  (half_shift 48).trans (shift_eq_div 16 48 2 1 (by decide +kernel) (by decide +kernel))
theorem freq048_pair : ([(-rhoF 48, 1 / 2 + ((48 + 1 : ℕ) : ℚ) / 32), (rhoF 48, 1 / 2 + (48 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3218525791 / 15625000000 : ℚ), (65 / 32 : ℚ)), ((3218525791 / 15625000000 : ℚ), (2 / 1 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq048_negative freq048_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq048_coefficient freq048_right_shift) rfl)

theorem freq049_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 49 0 = (6309231147 : ℕ) := by decide +kernel
theorem freq049_cross : (32 : ℤ) * 6309231147 * 31250000000 = 6309231147 * 1000000000000 := by decide +kernel
theorem freq049_coefficient : rhoF 49 = (6309231147 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq049_mass]
  exact scalar_eq_div 32 6309231147 1000000000000 31250000000 6309231147 (by decide +kernel) (by decide +kernel) freq049_cross
theorem freq049_negative : -rhoF 49 = (-6309231147 / 31250000000 : ℚ) :=
  signed_div freq049_coefficient
theorem freq049_left_shift : (1 / 2 : ℚ) + (50 : ℚ) / 32 = (33 / 16 : ℚ) :=
  (half_shift 50).trans (shift_eq_div 16 50 33 16 (by decide +kernel) (by decide +kernel))
theorem freq049_right_shift : (1 / 2 : ℚ) + (49 : ℚ) / 32 = (65 / 32 : ℚ) :=
  (half_shift 49).trans (shift_eq_div 16 49 65 32 (by decide +kernel) (by decide +kernel))
theorem freq049_pair : ([(-rhoF 49, 1 / 2 + ((49 + 1 : ℕ) : ℚ) / 32), (rhoF 49, 1 / 2 + (49 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-6309231147 / 31250000000 : ℚ), (33 / 16 : ℚ)), ((6309231147 / 31250000000 : ℚ), (65 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq049_negative freq049_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq049_coefficient freq049_right_shift) rfl)

theorem freq050_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 50 0 = (6185161616 : ℕ) := by decide +kernel
theorem freq050_cross : (32 : ℤ) * 6185161616 * 1953125000 = 386572601 * 1000000000000 := by decide +kernel
theorem freq050_coefficient : rhoF 50 = (386572601 / 1953125000 : ℚ) := by
  unfold rhoF
  rw [freq050_mass]
  exact scalar_eq_div 32 6185161616 1000000000000 1953125000 386572601 (by decide +kernel) (by decide +kernel) freq050_cross
theorem freq050_negative : -rhoF 50 = (-386572601 / 1953125000 : ℚ) :=
  signed_div freq050_coefficient
theorem freq050_left_shift : (1 / 2 : ℚ) + (51 : ℚ) / 32 = (67 / 32 : ℚ) :=
  (half_shift 51).trans (shift_eq_div 16 51 67 32 (by decide +kernel) (by decide +kernel))
theorem freq050_right_shift : (1 / 2 : ℚ) + (50 : ℚ) / 32 = (33 / 16 : ℚ) :=
  (half_shift 50).trans (shift_eq_div 16 50 33 16 (by decide +kernel) (by decide +kernel))
theorem freq050_pair : ([(-rhoF 50, 1 / 2 + ((50 + 1 : ℕ) : ℚ) / 32), (rhoF 50, 1 / 2 + (50 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-386572601 / 1953125000 : ℚ), (67 / 32 : ℚ)), ((386572601 / 1953125000 : ℚ), (33 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq050_negative freq050_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq050_coefficient freq050_right_shift) rfl)

theorem freq051_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 51 0 = (6064535710 : ℕ) := by decide +kernel
theorem freq051_cross : (32 : ℤ) * 6064535710 * 3125000000 = 606453571 * 1000000000000 := by decide +kernel
theorem freq051_coefficient : rhoF 51 = (606453571 / 3125000000 : ℚ) := by
  unfold rhoF
  rw [freq051_mass]
  exact scalar_eq_div 32 6064535710 1000000000000 3125000000 606453571 (by decide +kernel) (by decide +kernel) freq051_cross
theorem freq051_negative : -rhoF 51 = (-606453571 / 3125000000 : ℚ) :=
  signed_div freq051_coefficient
theorem freq051_left_shift : (1 / 2 : ℚ) + (52 : ℚ) / 32 = (17 / 8 : ℚ) :=
  (half_shift 52).trans (shift_eq_div 16 52 17 8 (by decide +kernel) (by decide +kernel))
theorem freq051_right_shift : (1 / 2 : ℚ) + (51 : ℚ) / 32 = (67 / 32 : ℚ) :=
  (half_shift 51).trans (shift_eq_div 16 51 67 32 (by decide +kernel) (by decide +kernel))
theorem freq051_pair : ([(-rhoF 51, 1 / 2 + ((51 + 1 : ℕ) : ℚ) / 32), (rhoF 51, 1 / 2 + (51 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-606453571 / 3125000000 : ℚ), (17 / 8 : ℚ)), ((606453571 / 3125000000 : ℚ), (67 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq051_negative freq051_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq051_coefficient freq051_right_shift) rfl)

theorem freq052_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 52 0 = (5947439752 : ℕ) := by decide +kernel
theorem freq052_cross : (32 : ℤ) * 5947439752 * 3906250000 = 743429969 * 1000000000000 := by decide +kernel
theorem freq052_coefficient : rhoF 52 = (743429969 / 3906250000 : ℚ) := by
  unfold rhoF
  rw [freq052_mass]
  exact scalar_eq_div 32 5947439752 1000000000000 3906250000 743429969 (by decide +kernel) (by decide +kernel) freq052_cross
theorem freq052_negative : -rhoF 52 = (-743429969 / 3906250000 : ℚ) :=
  signed_div freq052_coefficient
theorem freq052_left_shift : (1 / 2 : ℚ) + (53 : ℚ) / 32 = (69 / 32 : ℚ) :=
  (half_shift 53).trans (shift_eq_div 16 53 69 32 (by decide +kernel) (by decide +kernel))
theorem freq052_right_shift : (1 / 2 : ℚ) + (52 : ℚ) / 32 = (17 / 8 : ℚ) :=
  (half_shift 52).trans (shift_eq_div 16 52 17 8 (by decide +kernel) (by decide +kernel))
theorem freq052_pair : ([(-rhoF 52, 1 / 2 + ((52 + 1 : ℕ) : ℚ) / 32), (rhoF 52, 1 / 2 + (52 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-743429969 / 3906250000 : ℚ), (69 / 32 : ℚ)), ((743429969 / 3906250000 : ℚ), (17 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq052_negative freq052_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq052_coefficient freq052_right_shift) rfl)

theorem freq053_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 53 0 = (5833452793 : ℕ) := by decide +kernel
theorem freq053_cross : (32 : ℤ) * 5833452793 * 31250000000 = 5833452793 * 1000000000000 := by decide +kernel
theorem freq053_coefficient : rhoF 53 = (5833452793 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq053_mass]
  exact scalar_eq_div 32 5833452793 1000000000000 31250000000 5833452793 (by decide +kernel) (by decide +kernel) freq053_cross
theorem freq053_negative : -rhoF 53 = (-5833452793 / 31250000000 : ℚ) :=
  signed_div freq053_coefficient
theorem freq053_left_shift : (1 / 2 : ℚ) + (54 : ℚ) / 32 = (35 / 16 : ℚ) :=
  (half_shift 54).trans (shift_eq_div 16 54 35 16 (by decide +kernel) (by decide +kernel))
theorem freq053_right_shift : (1 / 2 : ℚ) + (53 : ℚ) / 32 = (69 / 32 : ℚ) :=
  (half_shift 53).trans (shift_eq_div 16 53 69 32 (by decide +kernel) (by decide +kernel))
theorem freq053_pair : ([(-rhoF 53, 1 / 2 + ((53 + 1 : ℕ) : ℚ) / 32), (rhoF 53, 1 / 2 + (53 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-5833452793 / 31250000000 : ℚ), (35 / 16 : ℚ)), ((5833452793 / 31250000000 : ℚ), (69 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq053_negative freq053_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq053_coefficient freq053_right_shift) rfl)

theorem freq054_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 54 0 = (5722408162 : ℕ) := by decide +kernel
theorem freq054_cross : (32 : ℤ) * 5722408162 * 15625000000 = 2861204081 * 1000000000000 := by decide +kernel
theorem freq054_coefficient : rhoF 54 = (2861204081 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq054_mass]
  exact scalar_eq_div 32 5722408162 1000000000000 15625000000 2861204081 (by decide +kernel) (by decide +kernel) freq054_cross
theorem freq054_negative : -rhoF 54 = (-2861204081 / 15625000000 : ℚ) :=
  signed_div freq054_coefficient
theorem freq054_left_shift : (1 / 2 : ℚ) + (55 : ℚ) / 32 = (71 / 32 : ℚ) :=
  (half_shift 55).trans (shift_eq_div 16 55 71 32 (by decide +kernel) (by decide +kernel))
theorem freq054_right_shift : (1 / 2 : ℚ) + (54 : ℚ) / 32 = (35 / 16 : ℚ) :=
  (half_shift 54).trans (shift_eq_div 16 54 35 16 (by decide +kernel) (by decide +kernel))
theorem freq054_pair : ([(-rhoF 54, 1 / 2 + ((54 + 1 : ℕ) : ℚ) / 32), (rhoF 54, 1 / 2 + (54 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2861204081 / 15625000000 : ℚ), (71 / 32 : ℚ)), ((2861204081 / 15625000000 : ℚ), (35 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq054_negative freq054_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq054_coefficient freq054_right_shift) rfl)

theorem freq055_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 55 0 = (5614330054 : ℕ) := by decide +kernel
theorem freq055_cross : (32 : ℤ) * 5614330054 * 15625000000 = 2807165027 * 1000000000000 := by decide +kernel
theorem freq055_coefficient : rhoF 55 = (2807165027 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq055_mass]
  exact scalar_eq_div 32 5614330054 1000000000000 15625000000 2807165027 (by decide +kernel) (by decide +kernel) freq055_cross
theorem freq055_negative : -rhoF 55 = (-2807165027 / 15625000000 : ℚ) :=
  signed_div freq055_coefficient
theorem freq055_left_shift : (1 / 2 : ℚ) + (56 : ℚ) / 32 = (9 / 4 : ℚ) :=
  (half_shift 56).trans (shift_eq_div 16 56 9 4 (by decide +kernel) (by decide +kernel))
theorem freq055_right_shift : (1 / 2 : ℚ) + (55 : ℚ) / 32 = (71 / 32 : ℚ) :=
  (half_shift 55).trans (shift_eq_div 16 55 71 32 (by decide +kernel) (by decide +kernel))
theorem freq055_pair : ([(-rhoF 55, 1 / 2 + ((55 + 1 : ℕ) : ℚ) / 32), (rhoF 55, 1 / 2 + (55 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2807165027 / 15625000000 : ℚ), (9 / 4 : ℚ)), ((2807165027 / 15625000000 : ℚ), (71 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq055_negative freq055_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq055_coefficient freq055_right_shift) rfl)

theorem freq056_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 56 0 = (5509070428 : ℕ) := by decide +kernel
theorem freq056_cross : (32 : ℤ) * 5509070428 * 7812500000 = 1377267607 * 1000000000000 := by decide +kernel
theorem freq056_coefficient : rhoF 56 = (1377267607 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq056_mass]
  exact scalar_eq_div 32 5509070428 1000000000000 7812500000 1377267607 (by decide +kernel) (by decide +kernel) freq056_cross
theorem freq056_negative : -rhoF 56 = (-1377267607 / 7812500000 : ℚ) :=
  signed_div freq056_coefficient
theorem freq056_left_shift : (1 / 2 : ℚ) + (57 : ℚ) / 32 = (73 / 32 : ℚ) :=
  (half_shift 57).trans (shift_eq_div 16 57 73 32 (by decide +kernel) (by decide +kernel))
theorem freq056_right_shift : (1 / 2 : ℚ) + (56 : ℚ) / 32 = (9 / 4 : ℚ) :=
  (half_shift 56).trans (shift_eq_div 16 56 9 4 (by decide +kernel) (by decide +kernel))
theorem freq056_pair : ([(-rhoF 56, 1 / 2 + ((56 + 1 : ℕ) : ℚ) / 32), (rhoF 56, 1 / 2 + (56 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1377267607 / 7812500000 : ℚ), (73 / 32 : ℚ)), ((1377267607 / 7812500000 : ℚ), (9 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq056_negative freq056_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq056_coefficient freq056_right_shift) rfl)

theorem freq057_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 57 0 = (5406297479 : ℕ) := by decide +kernel
theorem freq057_cross : (32 : ℤ) * 5406297479 * 31250000000 = 5406297479 * 1000000000000 := by decide +kernel
theorem freq057_coefficient : rhoF 57 = (5406297479 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq057_mass]
  exact scalar_eq_div 32 5406297479 1000000000000 31250000000 5406297479 (by decide +kernel) (by decide +kernel) freq057_cross
theorem freq057_negative : -rhoF 57 = (-5406297479 / 31250000000 : ℚ) :=
  signed_div freq057_coefficient
theorem freq057_left_shift : (1 / 2 : ℚ) + (58 : ℚ) / 32 = (37 / 16 : ℚ) :=
  (half_shift 58).trans (shift_eq_div 16 58 37 16 (by decide +kernel) (by decide +kernel))
theorem freq057_right_shift : (1 / 2 : ℚ) + (57 : ℚ) / 32 = (73 / 32 : ℚ) :=
  (half_shift 57).trans (shift_eq_div 16 57 73 32 (by decide +kernel) (by decide +kernel))
theorem freq057_pair : ([(-rhoF 57, 1 / 2 + ((57 + 1 : ℕ) : ℚ) / 32), (rhoF 57, 1 / 2 + (57 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-5406297479 / 31250000000 : ℚ), (37 / 16 : ℚ)), ((5406297479 / 31250000000 : ℚ), (73 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq057_negative freq057_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq057_coefficient freq057_right_shift) rfl)

theorem freq058_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 58 0 = (5306051246 : ℕ) := by decide +kernel
theorem freq058_cross : (32 : ℤ) * 5306051246 * 15625000000 = 2653025623 * 1000000000000 := by decide +kernel
theorem freq058_coefficient : rhoF 58 = (2653025623 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq058_mass]
  exact scalar_eq_div 32 5306051246 1000000000000 15625000000 2653025623 (by decide +kernel) (by decide +kernel) freq058_cross
theorem freq058_negative : -rhoF 58 = (-2653025623 / 15625000000 : ℚ) :=
  signed_div freq058_coefficient
theorem freq058_left_shift : (1 / 2 : ℚ) + (59 : ℚ) / 32 = (75 / 32 : ℚ) :=
  (half_shift 59).trans (shift_eq_div 16 59 75 32 (by decide +kernel) (by decide +kernel))
theorem freq058_right_shift : (1 / 2 : ℚ) + (58 : ℚ) / 32 = (37 / 16 : ℚ) :=
  (half_shift 58).trans (shift_eq_div 16 58 37 16 (by decide +kernel) (by decide +kernel))
theorem freq058_pair : ([(-rhoF 58, 1 / 2 + ((58 + 1 : ℕ) : ℚ) / 32), (rhoF 58, 1 / 2 + (58 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2653025623 / 15625000000 : ℚ), (75 / 32 : ℚ)), ((2653025623 / 15625000000 : ℚ), (37 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq058_negative freq058_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq058_coefficient freq058_right_shift) rfl)

theorem freq059_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 59 0 = (5208205682 : ℕ) := by decide +kernel
theorem freq059_cross : (32 : ℤ) * 5208205682 * 15625000000 = 2604102841 * 1000000000000 := by decide +kernel
theorem freq059_coefficient : rhoF 59 = (2604102841 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq059_mass]
  exact scalar_eq_div 32 5208205682 1000000000000 15625000000 2604102841 (by decide +kernel) (by decide +kernel) freq059_cross
theorem freq059_negative : -rhoF 59 = (-2604102841 / 15625000000 : ℚ) :=
  signed_div freq059_coefficient
theorem freq059_left_shift : (1 / 2 : ℚ) + (60 : ℚ) / 32 = (19 / 8 : ℚ) :=
  (half_shift 60).trans (shift_eq_div 16 60 19 8 (by decide +kernel) (by decide +kernel))
theorem freq059_right_shift : (1 / 2 : ℚ) + (59 : ℚ) / 32 = (75 / 32 : ℚ) :=
  (half_shift 59).trans (shift_eq_div 16 59 75 32 (by decide +kernel) (by decide +kernel))
theorem freq059_pair : ([(-rhoF 59, 1 / 2 + ((59 + 1 : ℕ) : ℚ) / 32), (rhoF 59, 1 / 2 + (59 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2604102841 / 15625000000 : ℚ), (19 / 8 : ℚ)), ((2604102841 / 15625000000 : ℚ), (75 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq059_negative freq059_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq059_coefficient freq059_right_shift) rfl)

theorem freq060_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 60 0 = (5112636416 : ℕ) := by decide +kernel
theorem freq060_cross : (32 : ℤ) * 5112636416 * 244140625 = 39942472 * 1000000000000 := by decide +kernel
theorem freq060_coefficient : rhoF 60 = (39942472 / 244140625 : ℚ) := by
  unfold rhoF
  rw [freq060_mass]
  exact scalar_eq_div 32 5112636416 1000000000000 244140625 39942472 (by decide +kernel) (by decide +kernel) freq060_cross
theorem freq060_negative : -rhoF 60 = (-39942472 / 244140625 : ℚ) :=
  signed_div freq060_coefficient
theorem freq060_left_shift : (1 / 2 : ℚ) + (61 : ℚ) / 32 = (77 / 32 : ℚ) :=
  (half_shift 61).trans (shift_eq_div 16 61 77 32 (by decide +kernel) (by decide +kernel))
theorem freq060_right_shift : (1 / 2 : ℚ) + (60 : ℚ) / 32 = (19 / 8 : ℚ) :=
  (half_shift 60).trans (shift_eq_div 16 60 19 8 (by decide +kernel) (by decide +kernel))
theorem freq060_pair : ([(-rhoF 60, 1 / 2 + ((60 + 1 : ℕ) : ℚ) / 32), (rhoF 60, 1 / 2 + (60 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-39942472 / 244140625 : ℚ), (77 / 32 : ℚ)), ((39942472 / 244140625 : ℚ), (19 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq060_negative freq060_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq060_coefficient freq060_right_shift) rfl)

theorem freq061_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 61 0 = (5019101081 : ℕ) := by decide +kernel
theorem freq061_cross : (32 : ℤ) * 5019101081 * 31250000000 = 5019101081 * 1000000000000 := by decide +kernel
theorem freq061_coefficient : rhoF 61 = (5019101081 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq061_mass]
  exact scalar_eq_div 32 5019101081 1000000000000 31250000000 5019101081 (by decide +kernel) (by decide +kernel) freq061_cross
theorem freq061_negative : -rhoF 61 = (-5019101081 / 31250000000 : ℚ) :=
  signed_div freq061_coefficient
theorem freq061_left_shift : (1 / 2 : ℚ) + (62 : ℚ) / 32 = (39 / 16 : ℚ) :=
  (half_shift 62).trans (shift_eq_div 16 62 39 16 (by decide +kernel) (by decide +kernel))
theorem freq061_right_shift : (1 / 2 : ℚ) + (61 : ℚ) / 32 = (77 / 32 : ℚ) :=
  (half_shift 61).trans (shift_eq_div 16 61 77 32 (by decide +kernel) (by decide +kernel))
theorem freq061_pair : ([(-rhoF 61, 1 / 2 + ((61 + 1 : ℕ) : ℚ) / 32), (rhoF 61, 1 / 2 + (61 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-5019101081 / 31250000000 : ℚ), (39 / 16 : ℚ)), ((5019101081 / 31250000000 : ℚ), (77 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq061_negative freq061_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq061_coefficient freq061_right_shift) rfl)

theorem freq062_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 62 0 = (4927776382 : ℕ) := by decide +kernel
theorem freq062_cross : (32 : ℤ) * 4927776382 * 15625000000 = 2463888191 * 1000000000000 := by decide +kernel
theorem freq062_coefficient : rhoF 62 = (2463888191 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq062_mass]
  exact scalar_eq_div 32 4927776382 1000000000000 15625000000 2463888191 (by decide +kernel) (by decide +kernel) freq062_cross
theorem freq062_negative : -rhoF 62 = (-2463888191 / 15625000000 : ℚ) :=
  signed_div freq062_coefficient
theorem freq062_left_shift : (1 / 2 : ℚ) + (63 : ℚ) / 32 = (79 / 32 : ℚ) :=
  (half_shift 63).trans (shift_eq_div 16 63 79 32 (by decide +kernel) (by decide +kernel))
theorem freq062_right_shift : (1 / 2 : ℚ) + (62 : ℚ) / 32 = (39 / 16 : ℚ) :=
  (half_shift 62).trans (shift_eq_div 16 62 39 16 (by decide +kernel) (by decide +kernel))
theorem freq062_pair : ([(-rhoF 62, 1 / 2 + ((62 + 1 : ℕ) : ℚ) / 32), (rhoF 62, 1 / 2 + (62 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2463888191 / 15625000000 : ℚ), (79 / 32 : ℚ)), ((2463888191 / 15625000000 : ℚ), (39 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq062_negative freq062_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq062_coefficient freq062_right_shift) rfl)

theorem freq063_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 63 0 = (4838267629 : ℕ) := by decide +kernel
theorem freq063_cross : (32 : ℤ) * 4838267629 * 31250000000 = 4838267629 * 1000000000000 := by decide +kernel
theorem freq063_coefficient : rhoF 63 = (4838267629 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq063_mass]
  exact scalar_eq_div 32 4838267629 1000000000000 31250000000 4838267629 (by decide +kernel) (by decide +kernel) freq063_cross
theorem freq063_negative : -rhoF 63 = (-4838267629 / 31250000000 : ℚ) :=
  signed_div freq063_coefficient
theorem freq063_left_shift : (1 / 2 : ℚ) + (64 : ℚ) / 32 = (5 / 2 : ℚ) :=
  (half_shift 64).trans (shift_eq_div 16 64 5 2 (by decide +kernel) (by decide +kernel))
theorem freq063_right_shift : (1 / 2 : ℚ) + (63 : ℚ) / 32 = (79 / 32 : ℚ) :=
  (half_shift 63).trans (shift_eq_div 16 63 79 32 (by decide +kernel) (by decide +kernel))
theorem freq063_pair : ([(-rhoF 63, 1 / 2 + ((63 + 1 : ℕ) : ℚ) / 32), (rhoF 63, 1 / 2 + (63 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-4838267629 / 31250000000 : ℚ), (5 / 2 : ℚ)), ((4838267629 / 31250000000 : ℚ), (79 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq063_negative freq063_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq063_coefficient freq063_right_shift) rfl)

theorem freq064_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 64 0 = (4750715744 : ℕ) := by decide +kernel
theorem freq064_cross : (32 : ℤ) * 4750715744 * 976562500 = 148459867 * 1000000000000 := by decide +kernel
theorem freq064_coefficient : rhoF 64 = (148459867 / 976562500 : ℚ) := by
  unfold rhoF
  rw [freq064_mass]
  exact scalar_eq_div 32 4750715744 1000000000000 976562500 148459867 (by decide +kernel) (by decide +kernel) freq064_cross
theorem freq064_negative : -rhoF 64 = (-148459867 / 976562500 : ℚ) :=
  signed_div freq064_coefficient
theorem freq064_left_shift : (1 / 2 : ℚ) + (65 : ℚ) / 32 = (81 / 32 : ℚ) :=
  (half_shift 65).trans (shift_eq_div 16 65 81 32 (by decide +kernel) (by decide +kernel))
theorem freq064_right_shift : (1 / 2 : ℚ) + (64 : ℚ) / 32 = (5 / 2 : ℚ) :=
  (half_shift 64).trans (shift_eq_div 16 64 5 2 (by decide +kernel) (by decide +kernel))
theorem freq064_pair : ([(-rhoF 64, 1 / 2 + ((64 + 1 : ℕ) : ℚ) / 32), (rhoF 64, 1 / 2 + (64 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-148459867 / 976562500 : ℚ), (81 / 32 : ℚ)), ((148459867 / 976562500 : ℚ), (5 / 2 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq064_negative freq064_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq064_coefficient freq064_right_shift) rfl)

theorem freq065_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 65 0 = (4664967812 : ℕ) := by decide +kernel
theorem freq065_cross : (32 : ℤ) * 4664967812 * 7812500000 = 1166241953 * 1000000000000 := by decide +kernel
theorem freq065_coefficient : rhoF 65 = (1166241953 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq065_mass]
  exact scalar_eq_div 32 4664967812 1000000000000 7812500000 1166241953 (by decide +kernel) (by decide +kernel) freq065_cross
theorem freq065_negative : -rhoF 65 = (-1166241953 / 7812500000 : ℚ) :=
  signed_div freq065_coefficient
theorem freq065_left_shift : (1 / 2 : ℚ) + (66 : ℚ) / 32 = (41 / 16 : ℚ) :=
  (half_shift 66).trans (shift_eq_div 16 66 41 16 (by decide +kernel) (by decide +kernel))
theorem freq065_right_shift : (1 / 2 : ℚ) + (65 : ℚ) / 32 = (81 / 32 : ℚ) :=
  (half_shift 65).trans (shift_eq_div 16 65 81 32 (by decide +kernel) (by decide +kernel))
theorem freq065_pair : ([(-rhoF 65, 1 / 2 + ((65 + 1 : ℕ) : ℚ) / 32), (rhoF 65, 1 / 2 + (65 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1166241953 / 7812500000 : ℚ), (41 / 16 : ℚ)), ((1166241953 / 7812500000 : ℚ), (81 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq065_negative freq065_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq065_coefficient freq065_right_shift) rfl)

theorem freq066_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 66 0 = (4580793712 : ℕ) := by decide +kernel
theorem freq066_cross : (32 : ℤ) * 4580793712 * 1953125000 = 286299607 * 1000000000000 := by decide +kernel
theorem freq066_coefficient : rhoF 66 = (286299607 / 1953125000 : ℚ) := by
  unfold rhoF
  rw [freq066_mass]
  exact scalar_eq_div 32 4580793712 1000000000000 1953125000 286299607 (by decide +kernel) (by decide +kernel) freq066_cross
theorem freq066_negative : -rhoF 66 = (-286299607 / 1953125000 : ℚ) :=
  signed_div freq066_coefficient
theorem freq066_left_shift : (1 / 2 : ℚ) + (67 : ℚ) / 32 = (83 / 32 : ℚ) :=
  (half_shift 67).trans (shift_eq_div 16 67 83 32 (by decide +kernel) (by decide +kernel))
theorem freq066_right_shift : (1 / 2 : ℚ) + (66 : ℚ) / 32 = (41 / 16 : ℚ) :=
  (half_shift 66).trans (shift_eq_div 16 66 41 16 (by decide +kernel) (by decide +kernel))
theorem freq066_pair : ([(-rhoF 66, 1 / 2 + ((66 + 1 : ℕ) : ℚ) / 32), (rhoF 66, 1 / 2 + (66 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-286299607 / 1953125000 : ℚ), (83 / 32 : ℚ)), ((286299607 / 1953125000 : ℚ), (41 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq066_negative freq066_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq066_coefficient freq066_right_shift) rfl)

theorem freq067_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 67 0 = (4498454109 : ℕ) := by decide +kernel
theorem freq067_cross : (32 : ℤ) * 4498454109 * 31250000000 = 4498454109 * 1000000000000 := by decide +kernel
theorem freq067_coefficient : rhoF 67 = (4498454109 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq067_mass]
  exact scalar_eq_div 32 4498454109 1000000000000 31250000000 4498454109 (by decide +kernel) (by decide +kernel) freq067_cross
theorem freq067_negative : -rhoF 67 = (-4498454109 / 31250000000 : ℚ) :=
  signed_div freq067_coefficient
theorem freq067_left_shift : (1 / 2 : ℚ) + (68 : ℚ) / 32 = (21 / 8 : ℚ) :=
  (half_shift 68).trans (shift_eq_div 16 68 21 8 (by decide +kernel) (by decide +kernel))
theorem freq067_right_shift : (1 / 2 : ℚ) + (67 : ℚ) / 32 = (83 / 32 : ℚ) :=
  (half_shift 67).trans (shift_eq_div 16 67 83 32 (by decide +kernel) (by decide +kernel))
theorem freq067_pair : ([(-rhoF 67, 1 / 2 + ((67 + 1 : ℕ) : ℚ) / 32), (rhoF 67, 1 / 2 + (67 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-4498454109 / 31250000000 : ℚ), (21 / 8 : ℚ)), ((4498454109 / 31250000000 : ℚ), (83 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq067_negative freq067_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq067_coefficient freq067_right_shift) rfl)

theorem freq068_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 68 0 = (4417474400 : ℕ) := by decide +kernel
theorem freq068_cross : (32 : ℤ) * 4417474400 * 39062500 = 5521843 * 1000000000000 := by decide +kernel
theorem freq068_coefficient : rhoF 68 = (5521843 / 39062500 : ℚ) := by
  unfold rhoF
  rw [freq068_mass]
  exact scalar_eq_div 32 4417474400 1000000000000 39062500 5521843 (by decide +kernel) (by decide +kernel) freq068_cross
theorem freq068_negative : -rhoF 68 = (-5521843 / 39062500 : ℚ) :=
  signed_div freq068_coefficient
theorem freq068_left_shift : (1 / 2 : ℚ) + (69 : ℚ) / 32 = (85 / 32 : ℚ) :=
  (half_shift 69).trans (shift_eq_div 16 69 85 32 (by decide +kernel) (by decide +kernel))
theorem freq068_right_shift : (1 / 2 : ℚ) + (68 : ℚ) / 32 = (21 / 8 : ℚ) :=
  (half_shift 68).trans (shift_eq_div 16 68 21 8 (by decide +kernel) (by decide +kernel))
theorem freq068_pair : ([(-rhoF 68, 1 / 2 + ((68 + 1 : ℕ) : ℚ) / 32), (rhoF 68, 1 / 2 + (68 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-5521843 / 39062500 : ℚ), (85 / 32 : ℚ)), ((5521843 / 39062500 : ℚ), (21 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq068_negative freq068_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq068_coefficient freq068_right_shift) rfl)

theorem freq069_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 69 0 = (4338020971 : ℕ) := by decide +kernel
theorem freq069_cross : (32 : ℤ) * 4338020971 * 31250000000 = 4338020971 * 1000000000000 := by decide +kernel
theorem freq069_coefficient : rhoF 69 = (4338020971 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq069_mass]
  exact scalar_eq_div 32 4338020971 1000000000000 31250000000 4338020971 (by decide +kernel) (by decide +kernel) freq069_cross
theorem freq069_negative : -rhoF 69 = (-4338020971 / 31250000000 : ℚ) :=
  signed_div freq069_coefficient
theorem freq069_left_shift : (1 / 2 : ℚ) + (70 : ℚ) / 32 = (43 / 16 : ℚ) :=
  (half_shift 70).trans (shift_eq_div 16 70 43 16 (by decide +kernel) (by decide +kernel))
theorem freq069_right_shift : (1 / 2 : ℚ) + (69 : ℚ) / 32 = (85 / 32 : ℚ) :=
  (half_shift 69).trans (shift_eq_div 16 69 85 32 (by decide +kernel) (by decide +kernel))
theorem freq069_pair : ([(-rhoF 69, 1 / 2 + ((69 + 1 : ℕ) : ℚ) / 32), (rhoF 69, 1 / 2 + (69 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-4338020971 / 31250000000 : ℚ), (43 / 16 : ℚ)), ((4338020971 / 31250000000 : ℚ), (85 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq069_negative freq069_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq069_coefficient freq069_right_shift) rfl)

theorem freq070_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 70 0 = (4259981483 : ℕ) := by decide +kernel
theorem freq070_cross : (32 : ℤ) * 4259981483 * 31250000000 = 4259981483 * 1000000000000 := by decide +kernel
theorem freq070_coefficient : rhoF 70 = (4259981483 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq070_mass]
  exact scalar_eq_div 32 4259981483 1000000000000 31250000000 4259981483 (by decide +kernel) (by decide +kernel) freq070_cross
theorem freq070_negative : -rhoF 70 = (-4259981483 / 31250000000 : ℚ) :=
  signed_div freq070_coefficient
theorem freq070_left_shift : (1 / 2 : ℚ) + (71 : ℚ) / 32 = (87 / 32 : ℚ) :=
  (half_shift 71).trans (shift_eq_div 16 71 87 32 (by decide +kernel) (by decide +kernel))
theorem freq070_right_shift : (1 / 2 : ℚ) + (70 : ℚ) / 32 = (43 / 16 : ℚ) :=
  (half_shift 70).trans (shift_eq_div 16 70 43 16 (by decide +kernel) (by decide +kernel))
theorem freq070_pair : ([(-rhoF 70, 1 / 2 + ((70 + 1 : ℕ) : ℚ) / 32), (rhoF 70, 1 / 2 + (70 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-4259981483 / 31250000000 : ℚ), (87 / 32 : ℚ)), ((4259981483 / 31250000000 : ℚ), (43 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq070_negative freq070_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq070_coefficient freq070_right_shift) rfl)

theorem freq071_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 71 0 = (4183402836 : ℕ) := by decide +kernel
theorem freq071_cross : (32 : ℤ) * 4183402836 * 7812500000 = 1045850709 * 1000000000000 := by decide +kernel
theorem freq071_coefficient : rhoF 71 = (1045850709 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq071_mass]
  exact scalar_eq_div 32 4183402836 1000000000000 7812500000 1045850709 (by decide +kernel) (by decide +kernel) freq071_cross
theorem freq071_negative : -rhoF 71 = (-1045850709 / 7812500000 : ℚ) :=
  signed_div freq071_coefficient
theorem freq071_left_shift : (1 / 2 : ℚ) + (72 : ℚ) / 32 = (11 / 4 : ℚ) :=
  (half_shift 72).trans (shift_eq_div 16 72 11 4 (by decide +kernel) (by decide +kernel))
theorem freq071_right_shift : (1 / 2 : ℚ) + (71 : ℚ) / 32 = (87 / 32 : ℚ) :=
  (half_shift 71).trans (shift_eq_div 16 71 87 32 (by decide +kernel) (by decide +kernel))
theorem freq071_pair : ([(-rhoF 71, 1 / 2 + ((71 + 1 : ℕ) : ℚ) / 32), (rhoF 71, 1 / 2 + (71 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1045850709 / 7812500000 : ℚ), (11 / 4 : ℚ)), ((1045850709 / 7812500000 : ℚ), (87 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq071_negative freq071_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq071_coefficient freq071_right_shift) rfl)

theorem freq072_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 72 0 = (4108097220 : ℕ) := by decide +kernel
theorem freq072_cross : (32 : ℤ) * 4108097220 * 1562500000 = 205404861 * 1000000000000 := by decide +kernel
theorem freq072_coefficient : rhoF 72 = (205404861 / 1562500000 : ℚ) := by
  unfold rhoF
  rw [freq072_mass]
  exact scalar_eq_div 32 4108097220 1000000000000 1562500000 205404861 (by decide +kernel) (by decide +kernel) freq072_cross
theorem freq072_negative : -rhoF 72 = (-205404861 / 1562500000 : ℚ) :=
  signed_div freq072_coefficient
theorem freq072_left_shift : (1 / 2 : ℚ) + (73 : ℚ) / 32 = (89 / 32 : ℚ) :=
  (half_shift 73).trans (shift_eq_div 16 73 89 32 (by decide +kernel) (by decide +kernel))
theorem freq072_right_shift : (1 / 2 : ℚ) + (72 : ℚ) / 32 = (11 / 4 : ℚ) :=
  (half_shift 72).trans (shift_eq_div 16 72 11 4 (by decide +kernel) (by decide +kernel))
theorem freq072_pair : ([(-rhoF 72, 1 / 2 + ((72 + 1 : ℕ) : ℚ) / 32), (rhoF 72, 1 / 2 + (72 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-205404861 / 1562500000 : ℚ), (89 / 32 : ℚ)), ((205404861 / 1562500000 : ℚ), (11 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq072_negative freq072_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq072_coefficient freq072_right_shift) rfl)

theorem freq073_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 73 0 = (4034019748 : ℕ) := by decide +kernel
theorem freq073_cross : (32 : ℤ) * 4034019748 * 7812500000 = 1008504937 * 1000000000000 := by decide +kernel
theorem freq073_coefficient : rhoF 73 = (1008504937 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq073_mass]
  exact scalar_eq_div 32 4034019748 1000000000000 7812500000 1008504937 (by decide +kernel) (by decide +kernel) freq073_cross
theorem freq073_negative : -rhoF 73 = (-1008504937 / 7812500000 : ℚ) :=
  signed_div freq073_coefficient
theorem freq073_left_shift : (1 / 2 : ℚ) + (74 : ℚ) / 32 = (45 / 16 : ℚ) :=
  (half_shift 74).trans (shift_eq_div 16 74 45 16 (by decide +kernel) (by decide +kernel))
theorem freq073_right_shift : (1 / 2 : ℚ) + (73 : ℚ) / 32 = (89 / 32 : ℚ) :=
  (half_shift 73).trans (shift_eq_div 16 73 89 32 (by decide +kernel) (by decide +kernel))
theorem freq073_pair : ([(-rhoF 73, 1 / 2 + ((73 + 1 : ℕ) : ℚ) / 32), (rhoF 73, 1 / 2 + (73 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1008504937 / 7812500000 : ℚ), (45 / 16 : ℚ)), ((1008504937 / 7812500000 : ℚ), (89 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq073_negative freq073_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq073_coefficient freq073_right_shift) rfl)

theorem freq074_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 74 0 = (3961156987 : ℕ) := by decide +kernel
theorem freq074_cross : (32 : ℤ) * 3961156987 * 31250000000 = 3961156987 * 1000000000000 := by decide +kernel
theorem freq074_coefficient : rhoF 74 = (3961156987 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq074_mass]
  exact scalar_eq_div 32 3961156987 1000000000000 31250000000 3961156987 (by decide +kernel) (by decide +kernel) freq074_cross
theorem freq074_negative : -rhoF 74 = (-3961156987 / 31250000000 : ℚ) :=
  signed_div freq074_coefficient
theorem freq074_left_shift : (1 / 2 : ℚ) + (75 : ℚ) / 32 = (91 / 32 : ℚ) :=
  (half_shift 75).trans (shift_eq_div 16 75 91 32 (by decide +kernel) (by decide +kernel))
theorem freq074_right_shift : (1 / 2 : ℚ) + (74 : ℚ) / 32 = (45 / 16 : ℚ) :=
  (half_shift 74).trans (shift_eq_div 16 74 45 16 (by decide +kernel) (by decide +kernel))
theorem freq074_pair : ([(-rhoF 74, 1 / 2 + ((74 + 1 : ℕ) : ℚ) / 32), (rhoF 74, 1 / 2 + (74 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3961156987 / 31250000000 : ℚ), (91 / 32 : ℚ)), ((3961156987 / 31250000000 : ℚ), (45 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq074_negative freq074_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq074_coefficient freq074_right_shift) rfl)

theorem freq075_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 75 0 = (3889371226 : ℕ) := by decide +kernel
theorem freq075_cross : (32 : ℤ) * 3889371226 * 15625000000 = 1944685613 * 1000000000000 := by decide +kernel
theorem freq075_coefficient : rhoF 75 = (1944685613 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq075_mass]
  exact scalar_eq_div 32 3889371226 1000000000000 15625000000 1944685613 (by decide +kernel) (by decide +kernel) freq075_cross
theorem freq075_negative : -rhoF 75 = (-1944685613 / 15625000000 : ℚ) :=
  signed_div freq075_coefficient
theorem freq075_left_shift : (1 / 2 : ℚ) + (76 : ℚ) / 32 = (23 / 8 : ℚ) :=
  (half_shift 76).trans (shift_eq_div 16 76 23 8 (by decide +kernel) (by decide +kernel))
theorem freq075_right_shift : (1 / 2 : ℚ) + (75 : ℚ) / 32 = (91 / 32 : ℚ) :=
  (half_shift 75).trans (shift_eq_div 16 75 91 32 (by decide +kernel) (by decide +kernel))
theorem freq075_pair : ([(-rhoF 75, 1 / 2 + ((75 + 1 : ℕ) : ℚ) / 32), (rhoF 75, 1 / 2 + (75 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1944685613 / 15625000000 : ℚ), (23 / 8 : ℚ)), ((1944685613 / 15625000000 : ℚ), (91 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq075_negative freq075_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq075_coefficient freq075_right_shift) rfl)

theorem freq076_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 76 0 = (3818701545 : ℕ) := by decide +kernel
theorem freq076_cross : (32 : ℤ) * 3818701545 * 6250000000 = 763740309 * 1000000000000 := by decide +kernel
theorem freq076_coefficient : rhoF 76 = (763740309 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq076_mass]
  exact scalar_eq_div 32 3818701545 1000000000000 6250000000 763740309 (by decide +kernel) (by decide +kernel) freq076_cross
theorem freq076_negative : -rhoF 76 = (-763740309 / 6250000000 : ℚ) :=
  signed_div freq076_coefficient
theorem freq076_left_shift : (1 / 2 : ℚ) + (77 : ℚ) / 32 = (93 / 32 : ℚ) :=
  (half_shift 77).trans (shift_eq_div 16 77 93 32 (by decide +kernel) (by decide +kernel))
theorem freq076_right_shift : (1 / 2 : ℚ) + (76 : ℚ) / 32 = (23 / 8 : ℚ) :=
  (half_shift 76).trans (shift_eq_div 16 76 23 8 (by decide +kernel) (by decide +kernel))
theorem freq076_pair : ([(-rhoF 76, 1 / 2 + ((76 + 1 : ℕ) : ℚ) / 32), (rhoF 76, 1 / 2 + (76 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-763740309 / 6250000000 : ℚ), (93 / 32 : ℚ)), ((763740309 / 6250000000 : ℚ), (23 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq076_negative freq076_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq076_coefficient freq076_right_shift) rfl)

theorem freq077_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 77 0 = (3749041842 : ℕ) := by decide +kernel
theorem freq077_cross : (32 : ℤ) * 3749041842 * 15625000000 = 1874520921 * 1000000000000 := by decide +kernel
theorem freq077_coefficient : rhoF 77 = (1874520921 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq077_mass]
  exact scalar_eq_div 32 3749041842 1000000000000 15625000000 1874520921 (by decide +kernel) (by decide +kernel) freq077_cross
theorem freq077_negative : -rhoF 77 = (-1874520921 / 15625000000 : ℚ) :=
  signed_div freq077_coefficient
theorem freq077_left_shift : (1 / 2 : ℚ) + (78 : ℚ) / 32 = (47 / 16 : ℚ) :=
  (half_shift 78).trans (shift_eq_div 16 78 47 16 (by decide +kernel) (by decide +kernel))
theorem freq077_right_shift : (1 / 2 : ℚ) + (77 : ℚ) / 32 = (93 / 32 : ℚ) :=
  (half_shift 77).trans (shift_eq_div 16 77 93 32 (by decide +kernel) (by decide +kernel))
theorem freq077_pair : ([(-rhoF 77, 1 / 2 + ((77 + 1 : ℕ) : ℚ) / 32), (rhoF 77, 1 / 2 + (77 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1874520921 / 15625000000 : ℚ), (47 / 16 : ℚ)), ((1874520921 / 15625000000 : ℚ), (93 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq077_negative freq077_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq077_coefficient freq077_right_shift) rfl)

theorem freq078_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 78 0 = (3680292200 : ℕ) := by decide +kernel
theorem freq078_cross : (32 : ℤ) * 3680292200 * 156250000 = 18401461 * 1000000000000 := by decide +kernel
theorem freq078_coefficient : rhoF 78 = (18401461 / 156250000 : ℚ) := by
  unfold rhoF
  rw [freq078_mass]
  exact scalar_eq_div 32 3680292200 1000000000000 156250000 18401461 (by decide +kernel) (by decide +kernel) freq078_cross
theorem freq078_negative : -rhoF 78 = (-18401461 / 156250000 : ℚ) :=
  signed_div freq078_coefficient
theorem freq078_left_shift : (1 / 2 : ℚ) + (79 : ℚ) / 32 = (95 / 32 : ℚ) :=
  (half_shift 79).trans (shift_eq_div 16 79 95 32 (by decide +kernel) (by decide +kernel))
theorem freq078_right_shift : (1 / 2 : ℚ) + (78 : ℚ) / 32 = (47 / 16 : ℚ) :=
  (half_shift 78).trans (shift_eq_div 16 78 47 16 (by decide +kernel) (by decide +kernel))
theorem freq078_pair : ([(-rhoF 78, 1 / 2 + ((78 + 1 : ℕ) : ℚ) / 32), (rhoF 78, 1 / 2 + (78 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-18401461 / 156250000 : ℚ), (95 / 32 : ℚ)), ((18401461 / 156250000 : ℚ), (47 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq078_negative freq078_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq078_coefficient freq078_right_shift) rfl)

theorem freq079_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 79 0 = (3612546428 : ℕ) := by decide +kernel
theorem freq079_cross : (32 : ℤ) * 3612546428 * 7812500000 = 903136607 * 1000000000000 := by decide +kernel
theorem freq079_coefficient : rhoF 79 = (903136607 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq079_mass]
  exact scalar_eq_div 32 3612546428 1000000000000 7812500000 903136607 (by decide +kernel) (by decide +kernel) freq079_cross
theorem freq079_negative : -rhoF 79 = (-903136607 / 7812500000 : ℚ) :=
  signed_div freq079_coefficient
theorem freq079_left_shift : (1 / 2 : ℚ) + (80 : ℚ) / 32 = (3 / 1 : ℚ) :=
  (half_shift 80).trans (shift_eq_div 16 80 3 1 (by decide +kernel) (by decide +kernel))
theorem freq079_right_shift : (1 / 2 : ℚ) + (79 : ℚ) / 32 = (95 / 32 : ℚ) :=
  (half_shift 79).trans (shift_eq_div 16 79 95 32 (by decide +kernel) (by decide +kernel))
theorem freq079_pair : ([(-rhoF 79, 1 / 2 + ((79 + 1 : ℕ) : ℚ) / 32), (rhoF 79, 1 / 2 + (79 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-903136607 / 7812500000 : ℚ), (3 / 1 : ℚ)), ((903136607 / 7812500000 : ℚ), (95 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq079_negative freq079_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq079_coefficient freq079_right_shift) rfl)

theorem freq080_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 80 0 = (3545724494 : ℕ) := by decide +kernel
theorem freq080_cross : (32 : ℤ) * 3545724494 * 15625000000 = 1772862247 * 1000000000000 := by decide +kernel
theorem freq080_coefficient : rhoF 80 = (1772862247 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq080_mass]
  exact scalar_eq_div 32 3545724494 1000000000000 15625000000 1772862247 (by decide +kernel) (by decide +kernel) freq080_cross
theorem freq080_negative : -rhoF 80 = (-1772862247 / 15625000000 : ℚ) :=
  signed_div freq080_coefficient
theorem freq080_left_shift : (1 / 2 : ℚ) + (81 : ℚ) / 32 = (97 / 32 : ℚ) :=
  (half_shift 81).trans (shift_eq_div 16 81 97 32 (by decide +kernel) (by decide +kernel))
theorem freq080_right_shift : (1 / 2 : ℚ) + (80 : ℚ) / 32 = (3 / 1 : ℚ) :=
  (half_shift 80).trans (shift_eq_div 16 80 3 1 (by decide +kernel) (by decide +kernel))
theorem freq080_pair : ([(-rhoF 80, 1 / 2 + ((80 + 1 : ℕ) : ℚ) / 32), (rhoF 80, 1 / 2 + (80 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1772862247 / 15625000000 : ℚ), (97 / 32 : ℚ)), ((1772862247 / 15625000000 : ℚ), (3 / 1 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq080_negative freq080_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq080_coefficient freq080_right_shift) rfl)

theorem freq081_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 81 0 = (3479731579 : ℕ) := by decide +kernel
theorem freq081_cross : (32 : ℤ) * 3479731579 * 31250000000 = 3479731579 * 1000000000000 := by decide +kernel
theorem freq081_coefficient : rhoF 81 = (3479731579 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq081_mass]
  exact scalar_eq_div 32 3479731579 1000000000000 31250000000 3479731579 (by decide +kernel) (by decide +kernel) freq081_cross
theorem freq081_negative : -rhoF 81 = (-3479731579 / 31250000000 : ℚ) :=
  signed_div freq081_coefficient
theorem freq081_left_shift : (1 / 2 : ℚ) + (82 : ℚ) / 32 = (49 / 16 : ℚ) :=
  (half_shift 82).trans (shift_eq_div 16 82 49 16 (by decide +kernel) (by decide +kernel))
theorem freq081_right_shift : (1 / 2 : ℚ) + (81 : ℚ) / 32 = (97 / 32 : ℚ) :=
  (half_shift 81).trans (shift_eq_div 16 81 97 32 (by decide +kernel) (by decide +kernel))
theorem freq081_pair : ([(-rhoF 81, 1 / 2 + ((81 + 1 : ℕ) : ℚ) / 32), (rhoF 81, 1 / 2 + (81 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3479731579 / 31250000000 : ℚ), (49 / 16 : ℚ)), ((3479731579 / 31250000000 : ℚ), (97 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq081_negative freq081_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq081_coefficient freq081_right_shift) rfl)

theorem freq082_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 82 0 = (3414568279 : ℕ) := by decide +kernel
theorem freq082_cross : (32 : ℤ) * 3414568279 * 31250000000 = 3414568279 * 1000000000000 := by decide +kernel
theorem freq082_coefficient : rhoF 82 = (3414568279 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq082_mass]
  exact scalar_eq_div 32 3414568279 1000000000000 31250000000 3414568279 (by decide +kernel) (by decide +kernel) freq082_cross
theorem freq082_negative : -rhoF 82 = (-3414568279 / 31250000000 : ℚ) :=
  signed_div freq082_coefficient
theorem freq082_left_shift : (1 / 2 : ℚ) + (83 : ℚ) / 32 = (99 / 32 : ℚ) :=
  (half_shift 83).trans (shift_eq_div 16 83 99 32 (by decide +kernel) (by decide +kernel))
theorem freq082_right_shift : (1 / 2 : ℚ) + (82 : ℚ) / 32 = (49 / 16 : ℚ) :=
  (half_shift 82).trans (shift_eq_div 16 82 49 16 (by decide +kernel) (by decide +kernel))
theorem freq082_pair : ([(-rhoF 82, 1 / 2 + ((82 + 1 : ℕ) : ℚ) / 32), (rhoF 82, 1 / 2 + (82 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3414568279 / 31250000000 : ℚ), (99 / 32 : ℚ)), ((3414568279 / 31250000000 : ℚ), (49 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq082_negative freq082_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq082_coefficient freq082_right_shift) rfl)

theorem freq083_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 83 0 = (3350160369 : ℕ) := by decide +kernel
theorem freq083_cross : (32 : ℤ) * 3350160369 * 31250000000 = 3350160369 * 1000000000000 := by decide +kernel
theorem freq083_coefficient : rhoF 83 = (3350160369 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq083_mass]
  exact scalar_eq_div 32 3350160369 1000000000000 31250000000 3350160369 (by decide +kernel) (by decide +kernel) freq083_cross
theorem freq083_negative : -rhoF 83 = (-3350160369 / 31250000000 : ℚ) :=
  signed_div freq083_coefficient
theorem freq083_left_shift : (1 / 2 : ℚ) + (84 : ℚ) / 32 = (25 / 8 : ℚ) :=
  (half_shift 84).trans (shift_eq_div 16 84 25 8 (by decide +kernel) (by decide +kernel))
theorem freq083_right_shift : (1 / 2 : ℚ) + (83 : ℚ) / 32 = (99 / 32 : ℚ) :=
  (half_shift 83).trans (shift_eq_div 16 83 99 32 (by decide +kernel) (by decide +kernel))
theorem freq083_pair : ([(-rhoF 83, 1 / 2 + ((83 + 1 : ℕ) : ℚ) / 32), (rhoF 83, 1 / 2 + (83 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3350160369 / 31250000000 : ℚ), (25 / 8 : ℚ)), ((3350160369 / 31250000000 : ℚ), (99 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq083_negative freq083_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq083_coefficient freq083_right_shift) rfl)

theorem freq084_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 84 0 = (3286488854 : ℕ) := by decide +kernel
theorem freq084_cross : (32 : ℤ) * 3286488854 * 15625000000 = 1643244427 * 1000000000000 := by decide +kernel
theorem freq084_coefficient : rhoF 84 = (1643244427 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq084_mass]
  exact scalar_eq_div 32 3286488854 1000000000000 15625000000 1643244427 (by decide +kernel) (by decide +kernel) freq084_cross
theorem freq084_negative : -rhoF 84 = (-1643244427 / 15625000000 : ℚ) :=
  signed_div freq084_coefficient
theorem freq084_left_shift : (1 / 2 : ℚ) + (85 : ℚ) / 32 = (101 / 32 : ℚ) :=
  (half_shift 85).trans (shift_eq_div 16 85 101 32 (by decide +kernel) (by decide +kernel))
theorem freq084_right_shift : (1 / 2 : ℚ) + (84 : ℚ) / 32 = (25 / 8 : ℚ) :=
  (half_shift 84).trans (shift_eq_div 16 84 25 8 (by decide +kernel) (by decide +kernel))
theorem freq084_pair : ([(-rhoF 84, 1 / 2 + ((84 + 1 : ℕ) : ℚ) / 32), (rhoF 84, 1 / 2 + (84 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1643244427 / 15625000000 : ℚ), (101 / 32 : ℚ)), ((1643244427 / 15625000000 : ℚ), (25 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq084_negative freq084_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq084_coefficient freq084_right_shift) rfl)

theorem freq085_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 85 0 = (3223492599 : ℕ) := by decide +kernel
theorem freq085_cross : (32 : ℤ) * 3223492599 * 31250000000 = 3223492599 * 1000000000000 := by decide +kernel
theorem freq085_coefficient : rhoF 85 = (3223492599 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq085_mass]
  exact scalar_eq_div 32 3223492599 1000000000000 31250000000 3223492599 (by decide +kernel) (by decide +kernel) freq085_cross
theorem freq085_negative : -rhoF 85 = (-3223492599 / 31250000000 : ℚ) :=
  signed_div freq085_coefficient
theorem freq085_left_shift : (1 / 2 : ℚ) + (86 : ℚ) / 32 = (51 / 16 : ℚ) :=
  (half_shift 86).trans (shift_eq_div 16 86 51 16 (by decide +kernel) (by decide +kernel))
theorem freq085_right_shift : (1 / 2 : ℚ) + (85 : ℚ) / 32 = (101 / 32 : ℚ) :=
  (half_shift 85).trans (shift_eq_div 16 85 101 32 (by decide +kernel) (by decide +kernel))
theorem freq085_pair : ([(-rhoF 85, 1 / 2 + ((85 + 1 : ℕ) : ℚ) / 32), (rhoF 85, 1 / 2 + (85 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3223492599 / 31250000000 : ℚ), (51 / 16 : ℚ)), ((3223492599 / 31250000000 : ℚ), (101 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq085_negative freq085_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq085_coefficient freq085_right_shift) rfl)

theorem freq086_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 86 0 = (3161153137 : ℕ) := by decide +kernel
theorem freq086_cross : (32 : ℤ) * 3161153137 * 31250000000 = 3161153137 * 1000000000000 := by decide +kernel
theorem freq086_coefficient : rhoF 86 = (3161153137 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq086_mass]
  exact scalar_eq_div 32 3161153137 1000000000000 31250000000 3161153137 (by decide +kernel) (by decide +kernel) freq086_cross
theorem freq086_negative : -rhoF 86 = (-3161153137 / 31250000000 : ℚ) :=
  signed_div freq086_coefficient
theorem freq086_left_shift : (1 / 2 : ℚ) + (87 : ℚ) / 32 = (103 / 32 : ℚ) :=
  (half_shift 87).trans (shift_eq_div 16 87 103 32 (by decide +kernel) (by decide +kernel))
theorem freq086_right_shift : (1 / 2 : ℚ) + (86 : ℚ) / 32 = (51 / 16 : ℚ) :=
  (half_shift 86).trans (shift_eq_div 16 86 51 16 (by decide +kernel) (by decide +kernel))
theorem freq086_pair : ([(-rhoF 86, 1 / 2 + ((86 + 1 : ℕ) : ℚ) / 32), (rhoF 86, 1 / 2 + (86 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3161153137 / 31250000000 : ℚ), (103 / 32 : ℚ)), ((3161153137 / 31250000000 : ℚ), (51 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq086_negative freq086_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq086_coefficient freq086_right_shift) rfl)

theorem freq087_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 87 0 = (3099411319 : ℕ) := by decide +kernel
theorem freq087_cross : (32 : ℤ) * 3099411319 * 31250000000 = 3099411319 * 1000000000000 := by decide +kernel
theorem freq087_coefficient : rhoF 87 = (3099411319 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq087_mass]
  exact scalar_eq_div 32 3099411319 1000000000000 31250000000 3099411319 (by decide +kernel) (by decide +kernel) freq087_cross
theorem freq087_negative : -rhoF 87 = (-3099411319 / 31250000000 : ℚ) :=
  signed_div freq087_coefficient
theorem freq087_left_shift : (1 / 2 : ℚ) + (88 : ℚ) / 32 = (13 / 4 : ℚ) :=
  (half_shift 88).trans (shift_eq_div 16 88 13 4 (by decide +kernel) (by decide +kernel))
theorem freq087_right_shift : (1 / 2 : ℚ) + (87 : ℚ) / 32 = (103 / 32 : ℚ) :=
  (half_shift 87).trans (shift_eq_div 16 87 103 32 (by decide +kernel) (by decide +kernel))
theorem freq087_pair : ([(-rhoF 87, 1 / 2 + ((87 + 1 : ℕ) : ℚ) / 32), (rhoF 87, 1 / 2 + (87 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-3099411319 / 31250000000 : ℚ), (13 / 4 : ℚ)), ((3099411319 / 31250000000 : ℚ), (103 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq087_negative freq087_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq087_coefficient freq087_right_shift) rfl)

theorem freq088_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 88 0 = (3038236155 : ℕ) := by decide +kernel
theorem freq088_cross : (32 : ℤ) * 3038236155 * 6250000000 = 607647231 * 1000000000000 := by decide +kernel
theorem freq088_coefficient : rhoF 88 = (607647231 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq088_mass]
  exact scalar_eq_div 32 3038236155 1000000000000 6250000000 607647231 (by decide +kernel) (by decide +kernel) freq088_cross
theorem freq088_negative : -rhoF 88 = (-607647231 / 6250000000 : ℚ) :=
  signed_div freq088_coefficient
theorem freq088_left_shift : (1 / 2 : ℚ) + (89 : ℚ) / 32 = (105 / 32 : ℚ) :=
  (half_shift 89).trans (shift_eq_div 16 89 105 32 (by decide +kernel) (by decide +kernel))
theorem freq088_right_shift : (1 / 2 : ℚ) + (88 : ℚ) / 32 = (13 / 4 : ℚ) :=
  (half_shift 88).trans (shift_eq_div 16 88 13 4 (by decide +kernel) (by decide +kernel))
theorem freq088_pair : ([(-rhoF 88, 1 / 2 + ((88 + 1 : ℕ) : ℚ) / 32), (rhoF 88, 1 / 2 + (88 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-607647231 / 6250000000 : ℚ), (105 / 32 : ℚ)), ((607647231 / 6250000000 : ℚ), (13 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq088_negative freq088_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq088_coefficient freq088_right_shift) rfl)

theorem freq089_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 89 0 = (2977590032 : ℕ) := by decide +kernel
theorem freq089_cross : (32 : ℤ) * 2977590032 * 1953125000 = 186099377 * 1000000000000 := by decide +kernel
theorem freq089_coefficient : rhoF 89 = (186099377 / 1953125000 : ℚ) := by
  unfold rhoF
  rw [freq089_mass]
  exact scalar_eq_div 32 2977590032 1000000000000 1953125000 186099377 (by decide +kernel) (by decide +kernel) freq089_cross
theorem freq089_negative : -rhoF 89 = (-186099377 / 1953125000 : ℚ) :=
  signed_div freq089_coefficient
theorem freq089_left_shift : (1 / 2 : ℚ) + (90 : ℚ) / 32 = (53 / 16 : ℚ) :=
  (half_shift 90).trans (shift_eq_div 16 90 53 16 (by decide +kernel) (by decide +kernel))
theorem freq089_right_shift : (1 / 2 : ℚ) + (89 : ℚ) / 32 = (105 / 32 : ℚ) :=
  (half_shift 89).trans (shift_eq_div 16 89 105 32 (by decide +kernel) (by decide +kernel))
theorem freq089_pair : ([(-rhoF 89, 1 / 2 + ((89 + 1 : ℕ) : ℚ) / 32), (rhoF 89, 1 / 2 + (89 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-186099377 / 1953125000 : ℚ), (53 / 16 : ℚ)), ((186099377 / 1953125000 : ℚ), (105 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq089_negative freq089_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq089_coefficient freq089_right_shift) rfl)

theorem freq090_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 90 0 = (2917428707 : ℕ) := by decide +kernel
theorem freq090_cross : (32 : ℤ) * 2917428707 * 31250000000 = 2917428707 * 1000000000000 := by decide +kernel
theorem freq090_coefficient : rhoF 90 = (2917428707 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq090_mass]
  exact scalar_eq_div 32 2917428707 1000000000000 31250000000 2917428707 (by decide +kernel) (by decide +kernel) freq090_cross
theorem freq090_negative : -rhoF 90 = (-2917428707 / 31250000000 : ℚ) :=
  signed_div freq090_coefficient
theorem freq090_left_shift : (1 / 2 : ℚ) + (91 : ℚ) / 32 = (107 / 32 : ℚ) :=
  (half_shift 91).trans (shift_eq_div 16 91 107 32 (by decide +kernel) (by decide +kernel))
theorem freq090_right_shift : (1 / 2 : ℚ) + (90 : ℚ) / 32 = (53 / 16 : ℚ) :=
  (half_shift 90).trans (shift_eq_div 16 90 53 16 (by decide +kernel) (by decide +kernel))
theorem freq090_pair : ([(-rhoF 90, 1 / 2 + ((90 + 1 : ℕ) : ℚ) / 32), (rhoF 90, 1 / 2 + (90 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2917428707 / 31250000000 : ℚ), (107 / 32 : ℚ)), ((2917428707 / 31250000000 : ℚ), (53 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq090_negative freq090_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq090_coefficient freq090_right_shift) rfl)

theorem freq091_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 91 0 = (2857715185 : ℕ) := by decide +kernel
theorem freq091_cross : (32 : ℤ) * 2857715185 * 6250000000 = 571543037 * 1000000000000 := by decide +kernel
theorem freq091_coefficient : rhoF 91 = (571543037 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq091_mass]
  exact scalar_eq_div 32 2857715185 1000000000000 6250000000 571543037 (by decide +kernel) (by decide +kernel) freq091_cross
theorem freq091_negative : -rhoF 91 = (-571543037 / 6250000000 : ℚ) :=
  signed_div freq091_coefficient
theorem freq091_left_shift : (1 / 2 : ℚ) + (92 : ℚ) / 32 = (27 / 8 : ℚ) :=
  (half_shift 92).trans (shift_eq_div 16 92 27 8 (by decide +kernel) (by decide +kernel))
theorem freq091_right_shift : (1 / 2 : ℚ) + (91 : ℚ) / 32 = (107 / 32 : ℚ) :=
  (half_shift 91).trans (shift_eq_div 16 91 107 32 (by decide +kernel) (by decide +kernel))
theorem freq091_pair : ([(-rhoF 91, 1 / 2 + ((91 + 1 : ℕ) : ℚ) / 32), (rhoF 91, 1 / 2 + (91 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-571543037 / 6250000000 : ℚ), (27 / 8 : ℚ)), ((571543037 / 6250000000 : ℚ), (107 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq091_negative freq091_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq091_coefficient freq091_right_shift) rfl)

theorem freq092_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 92 0 = (2798436348 : ℕ) := by decide +kernel
theorem freq092_cross : (32 : ℤ) * 2798436348 * 7812500000 = 699609087 * 1000000000000 := by decide +kernel
theorem freq092_coefficient : rhoF 92 = (699609087 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq092_mass]
  exact scalar_eq_div 32 2798436348 1000000000000 7812500000 699609087 (by decide +kernel) (by decide +kernel) freq092_cross
theorem freq092_negative : -rhoF 92 = (-699609087 / 7812500000 : ℚ) :=
  signed_div freq092_coefficient
theorem freq092_left_shift : (1 / 2 : ℚ) + (93 : ℚ) / 32 = (109 / 32 : ℚ) :=
  (half_shift 93).trans (shift_eq_div 16 93 109 32 (by decide +kernel) (by decide +kernel))
theorem freq092_right_shift : (1 / 2 : ℚ) + (92 : ℚ) / 32 = (27 / 8 : ℚ) :=
  (half_shift 92).trans (shift_eq_div 16 92 27 8 (by decide +kernel) (by decide +kernel))
theorem freq092_pair : ([(-rhoF 92, 1 / 2 + ((92 + 1 : ℕ) : ℚ) / 32), (rhoF 92, 1 / 2 + (92 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-699609087 / 7812500000 : ℚ), (109 / 32 : ℚ)), ((699609087 / 7812500000 : ℚ), (27 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq092_negative freq092_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq092_coefficient freq092_right_shift) rfl)

theorem freq093_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 93 0 = (2739600494 : ℕ) := by decide +kernel
theorem freq093_cross : (32 : ℤ) * 2739600494 * 15625000000 = 1369800247 * 1000000000000 := by decide +kernel
theorem freq093_coefficient : rhoF 93 = (1369800247 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq093_mass]
  exact scalar_eq_div 32 2739600494 1000000000000 15625000000 1369800247 (by decide +kernel) (by decide +kernel) freq093_cross
theorem freq093_negative : -rhoF 93 = (-1369800247 / 15625000000 : ℚ) :=
  signed_div freq093_coefficient
theorem freq093_left_shift : (1 / 2 : ℚ) + (94 : ℚ) / 32 = (55 / 16 : ℚ) :=
  (half_shift 94).trans (shift_eq_div 16 94 55 16 (by decide +kernel) (by decide +kernel))
theorem freq093_right_shift : (1 / 2 : ℚ) + (93 : ℚ) / 32 = (109 / 32 : ℚ) :=
  (half_shift 93).trans (shift_eq_div 16 93 109 32 (by decide +kernel) (by decide +kernel))
theorem freq093_pair : ([(-rhoF 93, 1 / 2 + ((93 + 1 : ℕ) : ℚ) / 32), (rhoF 93, 1 / 2 + (93 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1369800247 / 15625000000 : ℚ), (55 / 16 : ℚ)), ((1369800247 / 15625000000 : ℚ), (109 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq093_negative freq093_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq093_coefficient freq093_right_shift) rfl)

theorem freq094_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 94 0 = (2681111615 : ℕ) := by decide +kernel
theorem freq094_cross : (32 : ℤ) * 2681111615 * 6250000000 = 536222323 * 1000000000000 := by decide +kernel
theorem freq094_coefficient : rhoF 94 = (536222323 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq094_mass]
  exact scalar_eq_div 32 2681111615 1000000000000 6250000000 536222323 (by decide +kernel) (by decide +kernel) freq094_cross
theorem freq094_negative : -rhoF 94 = (-536222323 / 6250000000 : ℚ) :=
  signed_div freq094_coefficient
theorem freq094_left_shift : (1 / 2 : ℚ) + (95 : ℚ) / 32 = (111 / 32 : ℚ) :=
  (half_shift 95).trans (shift_eq_div 16 95 111 32 (by decide +kernel) (by decide +kernel))
theorem freq094_right_shift : (1 / 2 : ℚ) + (94 : ℚ) / 32 = (55 / 16 : ℚ) :=
  (half_shift 94).trans (shift_eq_div 16 94 55 16 (by decide +kernel) (by decide +kernel))
theorem freq094_pair : ([(-rhoF 94, 1 / 2 + ((94 + 1 : ℕ) : ℚ) / 32), (rhoF 94, 1 / 2 + (94 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-536222323 / 6250000000 : ℚ), (111 / 32 : ℚ)), ((536222323 / 6250000000 : ℚ), (55 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq094_negative freq094_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq094_coefficient freq094_right_shift) rfl)

theorem freq095_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 95 0 = (2622933203 : ℕ) := by decide +kernel
theorem freq095_cross : (32 : ℤ) * 2622933203 * 31250000000 = 2622933203 * 1000000000000 := by decide +kernel
theorem freq095_coefficient : rhoF 95 = (2622933203 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq095_mass]
  exact scalar_eq_div 32 2622933203 1000000000000 31250000000 2622933203 (by decide +kernel) (by decide +kernel) freq095_cross
theorem freq095_negative : -rhoF 95 = (-2622933203 / 31250000000 : ℚ) :=
  signed_div freq095_coefficient
theorem freq095_left_shift : (1 / 2 : ℚ) + (96 : ℚ) / 32 = (7 / 2 : ℚ) :=
  (half_shift 96).trans (shift_eq_div 16 96 7 2 (by decide +kernel) (by decide +kernel))
theorem freq095_right_shift : (1 / 2 : ℚ) + (95 : ℚ) / 32 = (111 / 32 : ℚ) :=
  (half_shift 95).trans (shift_eq_div 16 95 111 32 (by decide +kernel) (by decide +kernel))
theorem freq095_pair : ([(-rhoF 95, 1 / 2 + ((95 + 1 : ℕ) : ℚ) / 32), (rhoF 95, 1 / 2 + (95 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2622933203 / 31250000000 : ℚ), (7 / 2 : ℚ)), ((2622933203 / 31250000000 : ℚ), (111 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq095_negative freq095_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq095_coefficient freq095_right_shift) rfl)

theorem freq096_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 96 0 = (2564997784 : ℕ) := by decide +kernel
theorem freq096_cross : (32 : ℤ) * 2564997784 * 3906250000 = 320624723 * 1000000000000 := by decide +kernel
theorem freq096_coefficient : rhoF 96 = (320624723 / 3906250000 : ℚ) := by
  unfold rhoF
  rw [freq096_mass]
  exact scalar_eq_div 32 2564997784 1000000000000 3906250000 320624723 (by decide +kernel) (by decide +kernel) freq096_cross
theorem freq096_negative : -rhoF 96 = (-320624723 / 3906250000 : ℚ) :=
  signed_div freq096_coefficient
theorem freq096_left_shift : (1 / 2 : ℚ) + (97 : ℚ) / 32 = (113 / 32 : ℚ) :=
  (half_shift 97).trans (shift_eq_div 16 97 113 32 (by decide +kernel) (by decide +kernel))
theorem freq096_right_shift : (1 / 2 : ℚ) + (96 : ℚ) / 32 = (7 / 2 : ℚ) :=
  (half_shift 96).trans (shift_eq_div 16 96 7 2 (by decide +kernel) (by decide +kernel))
theorem freq096_pair : ([(-rhoF 96, 1 / 2 + ((96 + 1 : ℕ) : ℚ) / 32), (rhoF 96, 1 / 2 + (96 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-320624723 / 3906250000 : ℚ), (113 / 32 : ℚ)), ((320624723 / 3906250000 : ℚ), (7 / 2 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq096_negative freq096_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq096_coefficient freq096_right_shift) rfl)

theorem freq097_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 97 0 = (2507284390 : ℕ) := by decide +kernel
theorem freq097_cross : (32 : ℤ) * 2507284390 * 3125000000 = 250728439 * 1000000000000 := by decide +kernel
theorem freq097_coefficient : rhoF 97 = (250728439 / 3125000000 : ℚ) := by
  unfold rhoF
  rw [freq097_mass]
  exact scalar_eq_div 32 2507284390 1000000000000 3125000000 250728439 (by decide +kernel) (by decide +kernel) freq097_cross
theorem freq097_negative : -rhoF 97 = (-250728439 / 3125000000 : ℚ) :=
  signed_div freq097_coefficient
theorem freq097_left_shift : (1 / 2 : ℚ) + (98 : ℚ) / 32 = (57 / 16 : ℚ) :=
  (half_shift 98).trans (shift_eq_div 16 98 57 16 (by decide +kernel) (by decide +kernel))
theorem freq097_right_shift : (1 / 2 : ℚ) + (97 : ℚ) / 32 = (113 / 32 : ℚ) :=
  (half_shift 97).trans (shift_eq_div 16 97 113 32 (by decide +kernel) (by decide +kernel))
theorem freq097_pair : ([(-rhoF 97, 1 / 2 + ((97 + 1 : ℕ) : ℚ) / 32), (rhoF 97, 1 / 2 + (97 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-250728439 / 3125000000 : ℚ), (57 / 16 : ℚ)), ((250728439 / 3125000000 : ℚ), (113 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq097_negative freq097_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq097_coefficient freq097_right_shift) rfl)

theorem freq098_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 98 0 = (2449759036 : ℕ) := by decide +kernel
theorem freq098_cross : (32 : ℤ) * 2449759036 * 7812500000 = 612439759 * 1000000000000 := by decide +kernel
theorem freq098_coefficient : rhoF 98 = (612439759 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq098_mass]
  exact scalar_eq_div 32 2449759036 1000000000000 7812500000 612439759 (by decide +kernel) (by decide +kernel) freq098_cross
theorem freq098_negative : -rhoF 98 = (-612439759 / 7812500000 : ℚ) :=
  signed_div freq098_coefficient
theorem freq098_left_shift : (1 / 2 : ℚ) + (99 : ℚ) / 32 = (115 / 32 : ℚ) :=
  (half_shift 99).trans (shift_eq_div 16 99 115 32 (by decide +kernel) (by decide +kernel))
theorem freq098_right_shift : (1 / 2 : ℚ) + (98 : ℚ) / 32 = (57 / 16 : ℚ) :=
  (half_shift 98).trans (shift_eq_div 16 98 57 16 (by decide +kernel) (by decide +kernel))
theorem freq098_pair : ([(-rhoF 98, 1 / 2 + ((98 + 1 : ℕ) : ℚ) / 32), (rhoF 98, 1 / 2 + (98 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-612439759 / 7812500000 : ℚ), (115 / 32 : ℚ)), ((612439759 / 7812500000 : ℚ), (57 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq098_negative freq098_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq098_coefficient freq098_right_shift) rfl)

theorem freq099_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 99 0 = (2392343463 : ℕ) := by decide +kernel
theorem freq099_cross : (32 : ℤ) * 2392343463 * 31250000000 = 2392343463 * 1000000000000 := by decide +kernel
theorem freq099_coefficient : rhoF 99 = (2392343463 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq099_mass]
  exact scalar_eq_div 32 2392343463 1000000000000 31250000000 2392343463 (by decide +kernel) (by decide +kernel) freq099_cross
theorem freq099_negative : -rhoF 99 = (-2392343463 / 31250000000 : ℚ) :=
  signed_div freq099_coefficient
theorem freq099_left_shift : (1 / 2 : ℚ) + (100 : ℚ) / 32 = (29 / 8 : ℚ) :=
  (half_shift 100).trans (shift_eq_div 16 100 29 8 (by decide +kernel) (by decide +kernel))
theorem freq099_right_shift : (1 / 2 : ℚ) + (99 : ℚ) / 32 = (115 / 32 : ℚ) :=
  (half_shift 99).trans (shift_eq_div 16 99 115 32 (by decide +kernel) (by decide +kernel))
theorem freq099_pair : ([(-rhoF 99, 1 / 2 + ((99 + 1 : ℕ) : ℚ) / 32), (rhoF 99, 1 / 2 + (99 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2392343463 / 31250000000 : ℚ), (29 / 8 : ℚ)), ((2392343463 / 31250000000 : ℚ), (115 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq099_negative freq099_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq099_coefficient freq099_right_shift) rfl)

theorem freq100_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 100 0 = (2335034553 : ℕ) := by decide +kernel
theorem freq100_cross : (32 : ℤ) * 2335034553 * 31250000000 = 2335034553 * 1000000000000 := by decide +kernel
theorem freq100_coefficient : rhoF 100 = (2335034553 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq100_mass]
  exact scalar_eq_div 32 2335034553 1000000000000 31250000000 2335034553 (by decide +kernel) (by decide +kernel) freq100_cross
theorem freq100_negative : -rhoF 100 = (-2335034553 / 31250000000 : ℚ) :=
  signed_div freq100_coefficient
theorem freq100_left_shift : (1 / 2 : ℚ) + (101 : ℚ) / 32 = (117 / 32 : ℚ) :=
  (half_shift 101).trans (shift_eq_div 16 101 117 32 (by decide +kernel) (by decide +kernel))
theorem freq100_right_shift : (1 / 2 : ℚ) + (100 : ℚ) / 32 = (29 / 8 : ℚ) :=
  (half_shift 100).trans (shift_eq_div 16 100 29 8 (by decide +kernel) (by decide +kernel))
theorem freq100_pair : ([(-rhoF 100, 1 / 2 + ((100 + 1 : ℕ) : ℚ) / 32), (rhoF 100, 1 / 2 + (100 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2335034553 / 31250000000 : ℚ), (117 / 32 : ℚ)), ((2335034553 / 31250000000 : ℚ), (29 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq100_negative freq100_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq100_coefficient freq100_right_shift) rfl)

theorem freq101_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 101 0 = (2277842210 : ℕ) := by decide +kernel
theorem freq101_cross : (32 : ℤ) * 2277842210 * 3125000000 = 227784221 * 1000000000000 := by decide +kernel
theorem freq101_coefficient : rhoF 101 = (227784221 / 3125000000 : ℚ) := by
  unfold rhoF
  rw [freq101_mass]
  exact scalar_eq_div 32 2277842210 1000000000000 3125000000 227784221 (by decide +kernel) (by decide +kernel) freq101_cross
theorem freq101_negative : -rhoF 101 = (-227784221 / 3125000000 : ℚ) :=
  signed_div freq101_coefficient
theorem freq101_left_shift : (1 / 2 : ℚ) + (102 : ℚ) / 32 = (59 / 16 : ℚ) :=
  (half_shift 102).trans (shift_eq_div 16 102 59 16 (by decide +kernel) (by decide +kernel))
theorem freq101_right_shift : (1 / 2 : ℚ) + (101 : ℚ) / 32 = (117 / 32 : ℚ) :=
  (half_shift 101).trans (shift_eq_div 16 101 117 32 (by decide +kernel) (by decide +kernel))
theorem freq101_pair : ([(-rhoF 101, 1 / 2 + ((101 + 1 : ℕ) : ℚ) / 32), (rhoF 101, 1 / 2 + (101 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-227784221 / 3125000000 : ℚ), (59 / 16 : ℚ)), ((227784221 / 3125000000 : ℚ), (117 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq101_negative freq101_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq101_coefficient freq101_right_shift) rfl)

theorem freq102_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 102 0 = (2220620731 : ℕ) := by decide +kernel
theorem freq102_cross : (32 : ℤ) * 2220620731 * 31250000000 = 2220620731 * 1000000000000 := by decide +kernel
theorem freq102_coefficient : rhoF 102 = (2220620731 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq102_mass]
  exact scalar_eq_div 32 2220620731 1000000000000 31250000000 2220620731 (by decide +kernel) (by decide +kernel) freq102_cross
theorem freq102_negative : -rhoF 102 = (-2220620731 / 31250000000 : ℚ) :=
  signed_div freq102_coefficient
theorem freq102_left_shift : (1 / 2 : ℚ) + (103 : ℚ) / 32 = (119 / 32 : ℚ) :=
  (half_shift 103).trans (shift_eq_div 16 103 119 32 (by decide +kernel) (by decide +kernel))
theorem freq102_right_shift : (1 / 2 : ℚ) + (102 : ℚ) / 32 = (59 / 16 : ℚ) :=
  (half_shift 102).trans (shift_eq_div 16 102 59 16 (by decide +kernel) (by decide +kernel))
theorem freq102_pair : ([(-rhoF 102, 1 / 2 + ((102 + 1 : ℕ) : ℚ) / 32), (rhoF 102, 1 / 2 + (102 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-2220620731 / 31250000000 : ℚ), (119 / 32 : ℚ)), ((2220620731 / 31250000000 : ℚ), (59 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq102_negative freq102_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq102_coefficient freq102_right_shift) rfl)

theorem freq103_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 103 0 = (2163406576 : ℕ) := by decide +kernel
theorem freq103_cross : (32 : ℤ) * 2163406576 * 1953125000 = 135212911 * 1000000000000 := by decide +kernel
theorem freq103_coefficient : rhoF 103 = (135212911 / 1953125000 : ℚ) := by
  unfold rhoF
  rw [freq103_mass]
  exact scalar_eq_div 32 2163406576 1000000000000 1953125000 135212911 (by decide +kernel) (by decide +kernel) freq103_cross
theorem freq103_negative : -rhoF 103 = (-135212911 / 1953125000 : ℚ) :=
  signed_div freq103_coefficient
theorem freq103_left_shift : (1 / 2 : ℚ) + (104 : ℚ) / 32 = (15 / 4 : ℚ) :=
  (half_shift 104).trans (shift_eq_div 16 104 15 4 (by decide +kernel) (by decide +kernel))
theorem freq103_right_shift : (1 / 2 : ℚ) + (103 : ℚ) / 32 = (119 / 32 : ℚ) :=
  (half_shift 103).trans (shift_eq_div 16 103 119 32 (by decide +kernel) (by decide +kernel))
theorem freq103_pair : ([(-rhoF 103, 1 / 2 + ((103 + 1 : ℕ) : ℚ) / 32), (rhoF 103, 1 / 2 + (103 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-135212911 / 1953125000 : ℚ), (15 / 4 : ℚ)), ((135212911 / 1953125000 : ℚ), (119 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq103_negative freq103_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq103_coefficient freq103_right_shift) rfl)

theorem freq104_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 104 0 = (2106084494 : ℕ) := by decide +kernel
theorem freq104_cross : (32 : ℤ) * 2106084494 * 15625000000 = 1053042247 * 1000000000000 := by decide +kernel
theorem freq104_coefficient : rhoF 104 = (1053042247 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq104_mass]
  exact scalar_eq_div 32 2106084494 1000000000000 15625000000 1053042247 (by decide +kernel) (by decide +kernel) freq104_cross
theorem freq104_negative : -rhoF 104 = (-1053042247 / 15625000000 : ℚ) :=
  signed_div freq104_coefficient
theorem freq104_left_shift : (1 / 2 : ℚ) + (105 : ℚ) / 32 = (121 / 32 : ℚ) :=
  (half_shift 105).trans (shift_eq_div 16 105 121 32 (by decide +kernel) (by decide +kernel))
theorem freq104_right_shift : (1 / 2 : ℚ) + (104 : ℚ) / 32 = (15 / 4 : ℚ) :=
  (half_shift 104).trans (shift_eq_div 16 104 15 4 (by decide +kernel) (by decide +kernel))
theorem freq104_pair : ([(-rhoF 104, 1 / 2 + ((104 + 1 : ℕ) : ℚ) / 32), (rhoF 104, 1 / 2 + (104 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1053042247 / 15625000000 : ℚ), (121 / 32 : ℚ)), ((1053042247 / 15625000000 : ℚ), (15 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq104_negative freq104_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq104_coefficient freq104_right_shift) rfl)

theorem freq105_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 105 0 = (2048614445 : ℕ) := by decide +kernel
theorem freq105_cross : (32 : ℤ) * 2048614445 * 6250000000 = 409722889 * 1000000000000 := by decide +kernel
theorem freq105_coefficient : rhoF 105 = (409722889 / 6250000000 : ℚ) := by
  unfold rhoF
  rw [freq105_mass]
  exact scalar_eq_div 32 2048614445 1000000000000 6250000000 409722889 (by decide +kernel) (by decide +kernel) freq105_cross
theorem freq105_negative : -rhoF 105 = (-409722889 / 6250000000 : ℚ) :=
  signed_div freq105_coefficient
theorem freq105_left_shift : (1 / 2 : ℚ) + (106 : ℚ) / 32 = (61 / 16 : ℚ) :=
  (half_shift 106).trans (shift_eq_div 16 106 61 16 (by decide +kernel) (by decide +kernel))
theorem freq105_right_shift : (1 / 2 : ℚ) + (105 : ℚ) / 32 = (121 / 32 : ℚ) :=
  (half_shift 105).trans (shift_eq_div 16 105 121 32 (by decide +kernel) (by decide +kernel))
theorem freq105_pair : ([(-rhoF 105, 1 / 2 + ((105 + 1 : ℕ) : ℚ) / 32), (rhoF 105, 1 / 2 + (105 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-409722889 / 6250000000 : ℚ), (61 / 16 : ℚ)), ((409722889 / 6250000000 : ℚ), (121 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq105_negative freq105_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq105_coefficient freq105_right_shift) rfl)

theorem freq106_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 106 0 = (1990903886 : ℕ) := by decide +kernel
theorem freq106_cross : (32 : ℤ) * 1990903886 * 15625000000 = 995451943 * 1000000000000 := by decide +kernel
theorem freq106_coefficient : rhoF 106 = (995451943 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq106_mass]
  exact scalar_eq_div 32 1990903886 1000000000000 15625000000 995451943 (by decide +kernel) (by decide +kernel) freq106_cross
theorem freq106_negative : -rhoF 106 = (-995451943 / 15625000000 : ℚ) :=
  signed_div freq106_coefficient
theorem freq106_left_shift : (1 / 2 : ℚ) + (107 : ℚ) / 32 = (123 / 32 : ℚ) :=
  (half_shift 107).trans (shift_eq_div 16 107 123 32 (by decide +kernel) (by decide +kernel))
theorem freq106_right_shift : (1 / 2 : ℚ) + (106 : ℚ) / 32 = (61 / 16 : ℚ) :=
  (half_shift 106).trans (shift_eq_div 16 106 61 16 (by decide +kernel) (by decide +kernel))
theorem freq106_pair : ([(-rhoF 106, 1 / 2 + ((106 + 1 : ℕ) : ℚ) / 32), (rhoF 106, 1 / 2 + (106 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-995451943 / 15625000000 : ℚ), (123 / 32 : ℚ)), ((995451943 / 15625000000 : ℚ), (61 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq106_negative freq106_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq106_coefficient freq106_right_shift) rfl)

theorem freq107_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 107 0 = (1932880867 : ℕ) := by decide +kernel
theorem freq107_cross : (32 : ℤ) * 1932880867 * 31250000000 = 1932880867 * 1000000000000 := by decide +kernel
theorem freq107_coefficient : rhoF 107 = (1932880867 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq107_mass]
  exact scalar_eq_div 32 1932880867 1000000000000 31250000000 1932880867 (by decide +kernel) (by decide +kernel) freq107_cross
theorem freq107_negative : -rhoF 107 = (-1932880867 / 31250000000 : ℚ) :=
  signed_div freq107_coefficient
theorem freq107_left_shift : (1 / 2 : ℚ) + (108 : ℚ) / 32 = (31 / 8 : ℚ) :=
  (half_shift 108).trans (shift_eq_div 16 108 31 8 (by decide +kernel) (by decide +kernel))
theorem freq107_right_shift : (1 / 2 : ℚ) + (107 : ℚ) / 32 = (123 / 32 : ℚ) :=
  (half_shift 107).trans (shift_eq_div 16 107 123 32 (by decide +kernel) (by decide +kernel))
theorem freq107_pair : ([(-rhoF 107, 1 / 2 + ((107 + 1 : ℕ) : ℚ) / 32), (rhoF 107, 1 / 2 + (107 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1932880867 / 31250000000 : ℚ), (31 / 8 : ℚ)), ((1932880867 / 31250000000 : ℚ), (123 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq107_negative freq107_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq107_coefficient freq107_right_shift) rfl)

theorem freq108_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 108 0 = (1874505729 : ℕ) := by decide +kernel
theorem freq108_cross : (32 : ℤ) * 1874505729 * 31250000000 = 1874505729 * 1000000000000 := by decide +kernel
theorem freq108_coefficient : rhoF 108 = (1874505729 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq108_mass]
  exact scalar_eq_div 32 1874505729 1000000000000 31250000000 1874505729 (by decide +kernel) (by decide +kernel) freq108_cross
theorem freq108_negative : -rhoF 108 = (-1874505729 / 31250000000 : ℚ) :=
  signed_div freq108_coefficient
theorem freq108_left_shift : (1 / 2 : ℚ) + (109 : ℚ) / 32 = (125 / 32 : ℚ) :=
  (half_shift 109).trans (shift_eq_div 16 109 125 32 (by decide +kernel) (by decide +kernel))
theorem freq108_right_shift : (1 / 2 : ℚ) + (108 : ℚ) / 32 = (31 / 8 : ℚ) :=
  (half_shift 108).trans (shift_eq_div 16 108 31 8 (by decide +kernel) (by decide +kernel))
theorem freq108_pair : ([(-rhoF 108, 1 / 2 + ((108 + 1 : ℕ) : ℚ) / 32), (rhoF 108, 1 / 2 + (108 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1874505729 / 31250000000 : ℚ), (125 / 32 : ℚ)), ((1874505729 / 31250000000 : ℚ), (31 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq108_negative freq108_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq108_coefficient freq108_right_shift) rfl)

theorem freq109_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 109 0 = (1815741823 : ℕ) := by decide +kernel
theorem freq109_cross : (32 : ℤ) * 1815741823 * 31250000000 = 1815741823 * 1000000000000 := by decide +kernel
theorem freq109_coefficient : rhoF 109 = (1815741823 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq109_mass]
  exact scalar_eq_div 32 1815741823 1000000000000 31250000000 1815741823 (by decide +kernel) (by decide +kernel) freq109_cross
theorem freq109_negative : -rhoF 109 = (-1815741823 / 31250000000 : ℚ) :=
  signed_div freq109_coefficient
theorem freq109_left_shift : (1 / 2 : ℚ) + (110 : ℚ) / 32 = (63 / 16 : ℚ) :=
  (half_shift 110).trans (shift_eq_div 16 110 63 16 (by decide +kernel) (by decide +kernel))
theorem freq109_right_shift : (1 / 2 : ℚ) + (109 : ℚ) / 32 = (125 / 32 : ℚ) :=
  (half_shift 109).trans (shift_eq_div 16 109 125 32 (by decide +kernel) (by decide +kernel))
theorem freq109_pair : ([(-rhoF 109, 1 / 2 + ((109 + 1 : ℕ) : ℚ) / 32), (rhoF 109, 1 / 2 + (109 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1815741823 / 31250000000 : ℚ), (63 / 16 : ℚ)), ((1815741823 / 31250000000 : ℚ), (125 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq109_negative freq109_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq109_coefficient freq109_right_shift) rfl)

theorem freq110_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 110 0 = (1756385216 : ℕ) := by decide +kernel
theorem freq110_cross : (32 : ℤ) * 1756385216 * 488281250 = 27443519 * 1000000000000 := by decide +kernel
theorem freq110_coefficient : rhoF 110 = (27443519 / 488281250 : ℚ) := by
  unfold rhoF
  rw [freq110_mass]
  exact scalar_eq_div 32 1756385216 1000000000000 488281250 27443519 (by decide +kernel) (by decide +kernel) freq110_cross
theorem freq110_negative : -rhoF 110 = (-27443519 / 488281250 : ℚ) :=
  signed_div freq110_coefficient
theorem freq110_left_shift : (1 / 2 : ℚ) + (111 : ℚ) / 32 = (127 / 32 : ℚ) :=
  (half_shift 111).trans (shift_eq_div 16 111 127 32 (by decide +kernel) (by decide +kernel))
theorem freq110_right_shift : (1 / 2 : ℚ) + (110 : ℚ) / 32 = (63 / 16 : ℚ) :=
  (half_shift 110).trans (shift_eq_div 16 110 63 16 (by decide +kernel) (by decide +kernel))
theorem freq110_pair : ([(-rhoF 110, 1 / 2 + ((110 + 1 : ℕ) : ℚ) / 32), (rhoF 110, 1 / 2 + (110 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-27443519 / 488281250 : ℚ), (127 / 32 : ℚ)), ((27443519 / 488281250 : ℚ), (63 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq110_negative freq110_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq110_coefficient freq110_right_shift) rfl)

theorem freq111_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 111 0 = (1696458343 : ℕ) := by decide +kernel
theorem freq111_cross : (32 : ℤ) * 1696458343 * 31250000000 = 1696458343 * 1000000000000 := by decide +kernel
theorem freq111_coefficient : rhoF 111 = (1696458343 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq111_mass]
  exact scalar_eq_div 32 1696458343 1000000000000 31250000000 1696458343 (by decide +kernel) (by decide +kernel) freq111_cross
theorem freq111_negative : -rhoF 111 = (-1696458343 / 31250000000 : ℚ) :=
  signed_div freq111_coefficient
theorem freq111_left_shift : (1 / 2 : ℚ) + (112 : ℚ) / 32 = (4 / 1 : ℚ) :=
  (half_shift 112).trans (shift_eq_div 16 112 4 1 (by decide +kernel) (by decide +kernel))
theorem freq111_right_shift : (1 / 2 : ℚ) + (111 : ℚ) / 32 = (127 / 32 : ℚ) :=
  (half_shift 111).trans (shift_eq_div 16 111 127 32 (by decide +kernel) (by decide +kernel))
theorem freq111_pair : ([(-rhoF 111, 1 / 2 + ((111 + 1 : ℕ) : ℚ) / 32), (rhoF 111, 1 / 2 + (111 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1696458343 / 31250000000 : ℚ), (4 / 1 : ℚ)), ((1696458343 / 31250000000 : ℚ), (127 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq111_negative freq111_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq111_coefficient freq111_right_shift) rfl)

theorem freq112_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 112 0 = (1635687308 : ℕ) := by decide +kernel
theorem freq112_cross : (32 : ℤ) * 1635687308 * 7812500000 = 408921827 * 1000000000000 := by decide +kernel
theorem freq112_coefficient : rhoF 112 = (408921827 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq112_mass]
  exact scalar_eq_div 32 1635687308 1000000000000 7812500000 408921827 (by decide +kernel) (by decide +kernel) freq112_cross
theorem freq112_negative : -rhoF 112 = (-408921827 / 7812500000 : ℚ) :=
  signed_div freq112_coefficient
theorem freq112_left_shift : (1 / 2 : ℚ) + (113 : ℚ) / 32 = (129 / 32 : ℚ) :=
  (half_shift 113).trans (shift_eq_div 16 113 129 32 (by decide +kernel) (by decide +kernel))
theorem freq112_right_shift : (1 / 2 : ℚ) + (112 : ℚ) / 32 = (4 / 1 : ℚ) :=
  (half_shift 112).trans (shift_eq_div 16 112 4 1 (by decide +kernel) (by decide +kernel))
theorem freq112_pair : ([(-rhoF 112, 1 / 2 + ((112 + 1 : ℕ) : ℚ) / 32), (rhoF 112, 1 / 2 + (112 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-408921827 / 7812500000 : ℚ), (129 / 32 : ℚ)), ((408921827 / 7812500000 : ℚ), (4 / 1 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq112_negative freq112_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq112_coefficient freq112_right_shift) rfl)

theorem freq113_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 113 0 = (1574165806 : ℕ) := by decide +kernel
theorem freq113_cross : (32 : ℤ) * 1574165806 * 15625000000 = 787082903 * 1000000000000 := by decide +kernel
theorem freq113_coefficient : rhoF 113 = (787082903 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq113_mass]
  exact scalar_eq_div 32 1574165806 1000000000000 15625000000 787082903 (by decide +kernel) (by decide +kernel) freq113_cross
theorem freq113_negative : -rhoF 113 = (-787082903 / 15625000000 : ℚ) :=
  signed_div freq113_coefficient
theorem freq113_left_shift : (1 / 2 : ℚ) + (114 : ℚ) / 32 = (65 / 16 : ℚ) :=
  (half_shift 114).trans (shift_eq_div 16 114 65 16 (by decide +kernel) (by decide +kernel))
theorem freq113_right_shift : (1 / 2 : ℚ) + (113 : ℚ) / 32 = (129 / 32 : ℚ) :=
  (half_shift 113).trans (shift_eq_div 16 113 129 32 (by decide +kernel) (by decide +kernel))
theorem freq113_pair : ([(-rhoF 113, 1 / 2 + ((113 + 1 : ℕ) : ℚ) / 32), (rhoF 113, 1 / 2 + (113 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-787082903 / 15625000000 : ℚ), (65 / 16 : ℚ)), ((787082903 / 15625000000 : ℚ), (129 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq113_negative freq113_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq113_coefficient freq113_right_shift) rfl)

theorem freq114_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 114 0 = (1511493831 : ℕ) := by decide +kernel
theorem freq114_cross : (32 : ℤ) * 1511493831 * 31250000000 = 1511493831 * 1000000000000 := by decide +kernel
theorem freq114_coefficient : rhoF 114 = (1511493831 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq114_mass]
  exact scalar_eq_div 32 1511493831 1000000000000 31250000000 1511493831 (by decide +kernel) (by decide +kernel) freq114_cross
theorem freq114_negative : -rhoF 114 = (-1511493831 / 31250000000 : ℚ) :=
  signed_div freq114_coefficient
theorem freq114_left_shift : (1 / 2 : ℚ) + (115 : ℚ) / 32 = (131 / 32 : ℚ) :=
  (half_shift 115).trans (shift_eq_div 16 115 131 32 (by decide +kernel) (by decide +kernel))
theorem freq114_right_shift : (1 / 2 : ℚ) + (114 : ℚ) / 32 = (65 / 16 : ℚ) :=
  (half_shift 114).trans (shift_eq_div 16 114 65 16 (by decide +kernel) (by decide +kernel))
theorem freq114_pair : ([(-rhoF 114, 1 / 2 + ((114 + 1 : ℕ) : ℚ) / 32), (rhoF 114, 1 / 2 + (114 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1511493831 / 31250000000 : ℚ), (131 / 32 : ℚ)), ((1511493831 / 31250000000 : ℚ), (65 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq114_negative freq114_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq114_coefficient freq114_right_shift) rfl)

theorem freq115_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 115 0 = (1447642731 : ℕ) := by decide +kernel
theorem freq115_cross : (32 : ℤ) * 1447642731 * 31250000000 = 1447642731 * 1000000000000 := by decide +kernel
theorem freq115_coefficient : rhoF 115 = (1447642731 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq115_mass]
  exact scalar_eq_div 32 1447642731 1000000000000 31250000000 1447642731 (by decide +kernel) (by decide +kernel) freq115_cross
theorem freq115_negative : -rhoF 115 = (-1447642731 / 31250000000 : ℚ) :=
  signed_div freq115_coefficient
theorem freq115_left_shift : (1 / 2 : ℚ) + (116 : ℚ) / 32 = (33 / 8 : ℚ) :=
  (half_shift 116).trans (shift_eq_div 16 116 33 8 (by decide +kernel) (by decide +kernel))
theorem freq115_right_shift : (1 / 2 : ℚ) + (115 : ℚ) / 32 = (131 / 32 : ℚ) :=
  (half_shift 115).trans (shift_eq_div 16 115 131 32 (by decide +kernel) (by decide +kernel))
theorem freq115_pair : ([(-rhoF 115, 1 / 2 + ((115 + 1 : ℕ) : ℚ) / 32), (rhoF 115, 1 / 2 + (115 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1447642731 / 31250000000 : ℚ), (33 / 8 : ℚ)), ((1447642731 / 31250000000 : ℚ), (131 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq115_negative freq115_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq115_coefficient freq115_right_shift) rfl)

theorem freq116_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 116 0 = (1382353180 : ℕ) := by decide +kernel
theorem freq116_cross : (32 : ℤ) * 1382353180 * 1562500000 = 69117659 * 1000000000000 := by decide +kernel
theorem freq116_coefficient : rhoF 116 = (69117659 / 1562500000 : ℚ) := by
  unfold rhoF
  rw [freq116_mass]
  exact scalar_eq_div 32 1382353180 1000000000000 1562500000 69117659 (by decide +kernel) (by decide +kernel) freq116_cross
theorem freq116_negative : -rhoF 116 = (-69117659 / 1562500000 : ℚ) :=
  signed_div freq116_coefficient
theorem freq116_left_shift : (1 / 2 : ℚ) + (117 : ℚ) / 32 = (133 / 32 : ℚ) :=
  (half_shift 117).trans (shift_eq_div 16 117 133 32 (by decide +kernel) (by decide +kernel))
theorem freq116_right_shift : (1 / 2 : ℚ) + (116 : ℚ) / 32 = (33 / 8 : ℚ) :=
  (half_shift 116).trans (shift_eq_div 16 116 33 8 (by decide +kernel) (by decide +kernel))
theorem freq116_pair : ([(-rhoF 116, 1 / 2 + ((116 + 1 : ℕ) : ℚ) / 32), (rhoF 116, 1 / 2 + (116 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-69117659 / 1562500000 : ℚ), (133 / 32 : ℚ)), ((69117659 / 1562500000 : ℚ), (33 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq116_negative freq116_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq116_coefficient freq116_right_shift) rfl)

theorem freq117_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 117 0 = (1315329709 : ℕ) := by decide +kernel
theorem freq117_cross : (32 : ℤ) * 1315329709 * 31250000000 = 1315329709 * 1000000000000 := by decide +kernel
theorem freq117_coefficient : rhoF 117 = (1315329709 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq117_mass]
  exact scalar_eq_div 32 1315329709 1000000000000 31250000000 1315329709 (by decide +kernel) (by decide +kernel) freq117_cross
theorem freq117_negative : -rhoF 117 = (-1315329709 / 31250000000 : ℚ) :=
  signed_div freq117_coefficient
theorem freq117_left_shift : (1 / 2 : ℚ) + (118 : ℚ) / 32 = (67 / 16 : ℚ) :=
  (half_shift 118).trans (shift_eq_div 16 118 67 16 (by decide +kernel) (by decide +kernel))
theorem freq117_right_shift : (1 / 2 : ℚ) + (117 : ℚ) / 32 = (133 / 32 : ℚ) :=
  (half_shift 117).trans (shift_eq_div 16 117 133 32 (by decide +kernel) (by decide +kernel))
theorem freq117_pair : ([(-rhoF 117, 1 / 2 + ((117 + 1 : ℕ) : ℚ) / 32), (rhoF 117, 1 / 2 + (117 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-1315329709 / 31250000000 : ℚ), (67 / 16 : ℚ)), ((1315329709 / 31250000000 : ℚ), (133 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq117_negative freq117_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq117_coefficient freq117_right_shift) rfl)

theorem freq118_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 118 0 = (1246354250 : ℕ) := by decide +kernel
theorem freq118_cross : (32 : ℤ) * 1246354250 * 125000000 = 4985417 * 1000000000000 := by decide +kernel
theorem freq118_coefficient : rhoF 118 = (4985417 / 125000000 : ℚ) := by
  unfold rhoF
  rw [freq118_mass]
  exact scalar_eq_div 32 1246354250 1000000000000 125000000 4985417 (by decide +kernel) (by decide +kernel) freq118_cross
theorem freq118_negative : -rhoF 118 = (-4985417 / 125000000 : ℚ) :=
  signed_div freq118_coefficient
theorem freq118_left_shift : (1 / 2 : ℚ) + (119 : ℚ) / 32 = (135 / 32 : ℚ) :=
  (half_shift 119).trans (shift_eq_div 16 119 135 32 (by decide +kernel) (by decide +kernel))
theorem freq118_right_shift : (1 / 2 : ℚ) + (118 : ℚ) / 32 = (67 / 16 : ℚ) :=
  (half_shift 118).trans (shift_eq_div 16 118 67 16 (by decide +kernel) (by decide +kernel))
theorem freq118_pair : ([(-rhoF 118, 1 / 2 + ((118 + 1 : ℕ) : ℚ) / 32), (rhoF 118, 1 / 2 + (118 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-4985417 / 125000000 : ℚ), (135 / 32 : ℚ)), ((4985417 / 125000000 : ℚ), (67 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq118_negative freq118_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq118_coefficient freq118_right_shift) rfl)

theorem freq119_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 119 0 = (1174893758 : ℕ) := by decide +kernel
theorem freq119_cross : (32 : ℤ) * 1174893758 * 15625000000 = 587446879 * 1000000000000 := by decide +kernel
theorem freq119_coefficient : rhoF 119 = (587446879 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq119_mass]
  exact scalar_eq_div 32 1174893758 1000000000000 15625000000 587446879 (by decide +kernel) (by decide +kernel) freq119_cross
theorem freq119_negative : -rhoF 119 = (-587446879 / 15625000000 : ℚ) :=
  signed_div freq119_coefficient
theorem freq119_left_shift : (1 / 2 : ℚ) + (120 : ℚ) / 32 = (17 / 4 : ℚ) :=
  (half_shift 120).trans (shift_eq_div 16 120 17 4 (by decide +kernel) (by decide +kernel))
theorem freq119_right_shift : (1 / 2 : ℚ) + (119 : ℚ) / 32 = (135 / 32 : ℚ) :=
  (half_shift 119).trans (shift_eq_div 16 119 135 32 (by decide +kernel) (by decide +kernel))
theorem freq119_pair : ([(-rhoF 119, 1 / 2 + ((119 + 1 : ℕ) : ℚ) / 32), (rhoF 119, 1 / 2 + (119 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-587446879 / 15625000000 : ℚ), (17 / 4 : ℚ)), ((587446879 / 15625000000 : ℚ), (135 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq119_negative freq119_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq119_coefficient freq119_right_shift) rfl)

theorem freq120_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 120 0 = (1100456174 : ℕ) := by decide +kernel
theorem freq120_cross : (32 : ℤ) * 1100456174 * 15625000000 = 550228087 * 1000000000000 := by decide +kernel
theorem freq120_coefficient : rhoF 120 = (550228087 / 15625000000 : ℚ) := by
  unfold rhoF
  rw [freq120_mass]
  exact scalar_eq_div 32 1100456174 1000000000000 15625000000 550228087 (by decide +kernel) (by decide +kernel) freq120_cross
theorem freq120_negative : -rhoF 120 = (-550228087 / 15625000000 : ℚ) :=
  signed_div freq120_coefficient
theorem freq120_left_shift : (1 / 2 : ℚ) + (121 : ℚ) / 32 = (137 / 32 : ℚ) :=
  (half_shift 121).trans (shift_eq_div 16 121 137 32 (by decide +kernel) (by decide +kernel))
theorem freq120_right_shift : (1 / 2 : ℚ) + (120 : ℚ) / 32 = (17 / 4 : ℚ) :=
  (half_shift 120).trans (shift_eq_div 16 120 17 4 (by decide +kernel) (by decide +kernel))
theorem freq120_pair : ([(-rhoF 120, 1 / 2 + ((120 + 1 : ℕ) : ℚ) / 32), (rhoF 120, 1 / 2 + (120 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-550228087 / 15625000000 : ℚ), (137 / 32 : ℚ)), ((550228087 / 15625000000 : ℚ), (17 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq120_negative freq120_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq120_coefficient freq120_right_shift) rfl)

theorem freq121_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 121 0 = (1022434150 : ℕ) := by decide +kernel
theorem freq121_cross : (32 : ℤ) * 1022434150 * 625000000 = 20448683 * 1000000000000 := by decide +kernel
theorem freq121_coefficient : rhoF 121 = (20448683 / 625000000 : ℚ) := by
  unfold rhoF
  rw [freq121_mass]
  exact scalar_eq_div 32 1022434150 1000000000000 625000000 20448683 (by decide +kernel) (by decide +kernel) freq121_cross
theorem freq121_negative : -rhoF 121 = (-20448683 / 625000000 : ℚ) :=
  signed_div freq121_coefficient
theorem freq121_left_shift : (1 / 2 : ℚ) + (122 : ℚ) / 32 = (69 / 16 : ℚ) :=
  (half_shift 122).trans (shift_eq_div 16 122 69 16 (by decide +kernel) (by decide +kernel))
theorem freq121_right_shift : (1 / 2 : ℚ) + (121 : ℚ) / 32 = (137 / 32 : ℚ) :=
  (half_shift 121).trans (shift_eq_div 16 121 137 32 (by decide +kernel) (by decide +kernel))
theorem freq121_pair : ([(-rhoF 121, 1 / 2 + ((121 + 1 : ℕ) : ℚ) / 32), (rhoF 121, 1 / 2 + (121 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-20448683 / 625000000 : ℚ), (69 / 16 : ℚ)), ((20448683 / 625000000 : ℚ), (137 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq121_negative freq121_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq121_coefficient freq121_right_shift) rfl)

theorem freq122_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 122 0 = (939734850 : ℕ) := by decide +kernel
theorem freq122_cross : (32 : ℤ) * 939734850 * 625000000 = 18794697 * 1000000000000 := by decide +kernel
theorem freq122_coefficient : rhoF 122 = (18794697 / 625000000 : ℚ) := by
  unfold rhoF
  rw [freq122_mass]
  exact scalar_eq_div 32 939734850 1000000000000 625000000 18794697 (by decide +kernel) (by decide +kernel) freq122_cross
theorem freq122_negative : -rhoF 122 = (-18794697 / 625000000 : ℚ) :=
  signed_div freq122_coefficient
theorem freq122_left_shift : (1 / 2 : ℚ) + (123 : ℚ) / 32 = (139 / 32 : ℚ) :=
  (half_shift 123).trans (shift_eq_div 16 123 139 32 (by decide +kernel) (by decide +kernel))
theorem freq122_right_shift : (1 / 2 : ℚ) + (122 : ℚ) / 32 = (69 / 16 : ℚ) :=
  (half_shift 122).trans (shift_eq_div 16 122 69 16 (by decide +kernel) (by decide +kernel))
theorem freq122_pair : ([(-rhoF 122, 1 / 2 + ((122 + 1 : ℕ) : ℚ) / 32), (rhoF 122, 1 / 2 + (122 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-18794697 / 625000000 : ℚ), (139 / 32 : ℚ)), ((18794697 / 625000000 : ℚ), (69 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq122_negative freq122_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq122_coefficient freq122_right_shift) rfl)

theorem freq123_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 123 0 = (851106630 : ℕ) := by decide +kernel
theorem freq123_cross : (32 : ℤ) * 851106630 * 3125000000 = 85110663 * 1000000000000 := by decide +kernel
theorem freq123_coefficient : rhoF 123 = (85110663 / 3125000000 : ℚ) := by
  unfold rhoF
  rw [freq123_mass]
  exact scalar_eq_div 32 851106630 1000000000000 3125000000 85110663 (by decide +kernel) (by decide +kernel) freq123_cross
theorem freq123_negative : -rhoF 123 = (-85110663 / 3125000000 : ℚ) :=
  signed_div freq123_coefficient
theorem freq123_left_shift : (1 / 2 : ℚ) + (124 : ℚ) / 32 = (35 / 8 : ℚ) :=
  (half_shift 124).trans (shift_eq_div 16 124 35 8 (by decide +kernel) (by decide +kernel))
theorem freq123_right_shift : (1 / 2 : ℚ) + (123 : ℚ) / 32 = (139 / 32 : ℚ) :=
  (half_shift 123).trans (shift_eq_div 16 123 139 32 (by decide +kernel) (by decide +kernel))
theorem freq123_pair : ([(-rhoF 123, 1 / 2 + ((123 + 1 : ℕ) : ℚ) / 32), (rhoF 123, 1 / 2 + (123 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-85110663 / 3125000000 : ℚ), (35 / 8 : ℚ)), ((85110663 / 3125000000 : ℚ), (139 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq123_negative freq123_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq123_coefficient freq123_right_shift) rfl)

theorem freq124_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 124 0 = (754445910 : ℕ) := by decide +kernel
theorem freq124_cross : (32 : ℤ) * 754445910 * 3125000000 = 75444591 * 1000000000000 := by decide +kernel
theorem freq124_coefficient : rhoF 124 = (75444591 / 3125000000 : ℚ) := by
  unfold rhoF
  rw [freq124_mass]
  exact scalar_eq_div 32 754445910 1000000000000 3125000000 75444591 (by decide +kernel) (by decide +kernel) freq124_cross
theorem freq124_negative : -rhoF 124 = (-75444591 / 3125000000 : ℚ) :=
  signed_div freq124_coefficient
theorem freq124_left_shift : (1 / 2 : ℚ) + (125 : ℚ) / 32 = (141 / 32 : ℚ) :=
  (half_shift 125).trans (shift_eq_div 16 125 141 32 (by decide +kernel) (by decide +kernel))
theorem freq124_right_shift : (1 / 2 : ℚ) + (124 : ℚ) / 32 = (35 / 8 : ℚ) :=
  (half_shift 124).trans (shift_eq_div 16 124 35 8 (by decide +kernel) (by decide +kernel))
theorem freq124_pair : ([(-rhoF 124, 1 / 2 + ((124 + 1 : ℕ) : ℚ) / 32), (rhoF 124, 1 / 2 + (124 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-75444591 / 3125000000 : ℚ), (141 / 32 : ℚ)), ((75444591 / 3125000000 : ℚ), (35 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq124_negative freq124_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq124_coefficient freq124_right_shift) rfl)

theorem freq125_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 125 0 = (646415525 : ℕ) := by decide +kernel
theorem freq125_cross : (32 : ℤ) * 646415525 * 1250000000 = 25856621 * 1000000000000 := by decide +kernel
theorem freq125_coefficient : rhoF 125 = (25856621 / 1250000000 : ℚ) := by
  unfold rhoF
  rw [freq125_mass]
  exact scalar_eq_div 32 646415525 1000000000000 1250000000 25856621 (by decide +kernel) (by decide +kernel) freq125_cross
theorem freq125_negative : -rhoF 125 = (-25856621 / 1250000000 : ℚ) :=
  signed_div freq125_coefficient
theorem freq125_left_shift : (1 / 2 : ℚ) + (126 : ℚ) / 32 = (71 / 16 : ℚ) :=
  (half_shift 126).trans (shift_eq_div 16 126 71 16 (by decide +kernel) (by decide +kernel))
theorem freq125_right_shift : (1 / 2 : ℚ) + (125 : ℚ) / 32 = (141 / 32 : ℚ) :=
  (half_shift 125).trans (shift_eq_div 16 125 141 32 (by decide +kernel) (by decide +kernel))
theorem freq125_pair : ([(-rhoF 125, 1 / 2 + ((125 + 1 : ℕ) : ℚ) / 32), (rhoF 125, 1 / 2 + (125 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-25856621 / 1250000000 : ℚ), (71 / 16 : ℚ)), ((25856621 / 1250000000 : ℚ), (141 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq125_negative freq125_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq125_coefficient freq125_right_shift) rfl)

theorem freq126_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 126 0 = (517649412 : ℕ) := by decide +kernel
theorem freq126_cross : (32 : ℤ) * 517649412 * 7812500000 = 129412353 * 1000000000000 := by decide +kernel
theorem freq126_coefficient : rhoF 126 = (129412353 / 7812500000 : ℚ) := by
  unfold rhoF
  rw [freq126_mass]
  exact scalar_eq_div 32 517649412 1000000000000 7812500000 129412353 (by decide +kernel) (by decide +kernel) freq126_cross
theorem freq126_negative : -rhoF 126 = (-129412353 / 7812500000 : ℚ) :=
  signed_div freq126_coefficient
theorem freq126_left_shift : (1 / 2 : ℚ) + (127 : ℚ) / 32 = (143 / 32 : ℚ) :=
  (half_shift 127).trans (shift_eq_div 16 127 143 32 (by decide +kernel) (by decide +kernel))
theorem freq126_right_shift : (1 / 2 : ℚ) + (126 : ℚ) / 32 = (71 / 16 : ℚ) :=
  (half_shift 126).trans (shift_eq_div 16 126 71 16 (by decide +kernel) (by decide +kernel))
theorem freq126_pair : ([(-rhoF 126, 1 / 2 + ((126 + 1 : ℕ) : ℚ) / 32), (rhoF 126, 1 / 2 + (126 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-129412353 / 7812500000 : ℚ), (143 / 32 : ℚ)), ((129412353 / 7812500000 : ℚ), (71 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq126_negative freq126_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq126_coefficient freq126_right_shift) rfl)

theorem freq127_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 127 0 = (366287711 : ℕ) := by decide +kernel
theorem freq127_cross : (32 : ℤ) * 366287711 * 31250000000 = 366287711 * 1000000000000 := by decide +kernel
theorem freq127_coefficient : rhoF 127 = (366287711 / 31250000000 : ℚ) := by
  unfold rhoF
  rw [freq127_mass]
  exact scalar_eq_div 32 366287711 1000000000000 31250000000 366287711 (by decide +kernel) (by decide +kernel) freq127_cross
theorem freq127_negative : -rhoF 127 = (-366287711 / 31250000000 : ℚ) :=
  signed_div freq127_coefficient
theorem freq127_left_shift : (1 / 2 : ℚ) + (128 : ℚ) / 32 = (9 / 2 : ℚ) :=
  (half_shift 128).trans (shift_eq_div 16 128 9 2 (by decide +kernel) (by decide +kernel))
theorem freq127_right_shift : (1 / 2 : ℚ) + (127 : ℚ) / 32 = (143 / 32 : ℚ) :=
  (half_shift 127).trans (shift_eq_div 16 127 143 32 (by decide +kernel) (by decide +kernel))
theorem freq127_pair : ([(-rhoF 127, 1 / 2 + ((127 + 1 : ℕ) : ℚ) / 32), (rhoF 127, 1 / 2 + (127 : ℚ) / 32)] : List (ℚ × ℚ)) = [((-366287711 / 31250000000 : ℚ), (9 / 2 : ℚ)), ((366287711 / 31250000000 : ℚ), (143 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq127_negative freq127_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq127_coefficient freq127_right_shift) rfl)

theorem freq128_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 128 0 = (0 : ℕ) := by decide +kernel
theorem freq128_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq128_coefficient : rhoF 128 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq128_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq128_cross
theorem freq128_negative : -rhoF 128 = (0 / 1 : ℚ) :=
  signed_div freq128_coefficient
theorem freq128_left_shift : (1 / 2 : ℚ) + (129 : ℚ) / 32 = (145 / 32 : ℚ) :=
  (half_shift 129).trans (shift_eq_div 16 129 145 32 (by decide +kernel) (by decide +kernel))
theorem freq128_right_shift : (1 / 2 : ℚ) + (128 : ℚ) / 32 = (9 / 2 : ℚ) :=
  (half_shift 128).trans (shift_eq_div 16 128 9 2 (by decide +kernel) (by decide +kernel))
theorem freq128_pair : ([(-rhoF 128, 1 / 2 + ((128 + 1 : ℕ) : ℚ) / 32), (rhoF 128, 1 / 2 + (128 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (145 / 32 : ℚ)), ((0 / 1 : ℚ), (9 / 2 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq128_negative freq128_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq128_coefficient freq128_right_shift) rfl)

theorem freq129_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 129 0 = (0 : ℕ) := by decide +kernel
theorem freq129_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq129_coefficient : rhoF 129 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq129_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq129_cross
theorem freq129_negative : -rhoF 129 = (0 / 1 : ℚ) :=
  signed_div freq129_coefficient
theorem freq129_left_shift : (1 / 2 : ℚ) + (130 : ℚ) / 32 = (73 / 16 : ℚ) :=
  (half_shift 130).trans (shift_eq_div 16 130 73 16 (by decide +kernel) (by decide +kernel))
theorem freq129_right_shift : (1 / 2 : ℚ) + (129 : ℚ) / 32 = (145 / 32 : ℚ) :=
  (half_shift 129).trans (shift_eq_div 16 129 145 32 (by decide +kernel) (by decide +kernel))
theorem freq129_pair : ([(-rhoF 129, 1 / 2 + ((129 + 1 : ℕ) : ℚ) / 32), (rhoF 129, 1 / 2 + (129 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (73 / 16 : ℚ)), ((0 / 1 : ℚ), (145 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq129_negative freq129_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq129_coefficient freq129_right_shift) rfl)

theorem freq130_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 130 0 = (0 : ℕ) := by decide +kernel
theorem freq130_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq130_coefficient : rhoF 130 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq130_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq130_cross
theorem freq130_negative : -rhoF 130 = (0 / 1 : ℚ) :=
  signed_div freq130_coefficient
theorem freq130_left_shift : (1 / 2 : ℚ) + (131 : ℚ) / 32 = (147 / 32 : ℚ) :=
  (half_shift 131).trans (shift_eq_div 16 131 147 32 (by decide +kernel) (by decide +kernel))
theorem freq130_right_shift : (1 / 2 : ℚ) + (130 : ℚ) / 32 = (73 / 16 : ℚ) :=
  (half_shift 130).trans (shift_eq_div 16 130 73 16 (by decide +kernel) (by decide +kernel))
theorem freq130_pair : ([(-rhoF 130, 1 / 2 + ((130 + 1 : ℕ) : ℚ) / 32), (rhoF 130, 1 / 2 + (130 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (147 / 32 : ℚ)), ((0 / 1 : ℚ), (73 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq130_negative freq130_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq130_coefficient freq130_right_shift) rfl)

theorem freq131_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 131 0 = (0 : ℕ) := by decide +kernel
theorem freq131_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq131_coefficient : rhoF 131 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq131_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq131_cross
theorem freq131_negative : -rhoF 131 = (0 / 1 : ℚ) :=
  signed_div freq131_coefficient
theorem freq131_left_shift : (1 / 2 : ℚ) + (132 : ℚ) / 32 = (37 / 8 : ℚ) :=
  (half_shift 132).trans (shift_eq_div 16 132 37 8 (by decide +kernel) (by decide +kernel))
theorem freq131_right_shift : (1 / 2 : ℚ) + (131 : ℚ) / 32 = (147 / 32 : ℚ) :=
  (half_shift 131).trans (shift_eq_div 16 131 147 32 (by decide +kernel) (by decide +kernel))
theorem freq131_pair : ([(-rhoF 131, 1 / 2 + ((131 + 1 : ℕ) : ℚ) / 32), (rhoF 131, 1 / 2 + (131 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (37 / 8 : ℚ)), ((0 / 1 : ℚ), (147 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq131_negative freq131_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq131_coefficient freq131_right_shift) rfl)

theorem freq132_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 132 0 = (0 : ℕ) := by decide +kernel
theorem freq132_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq132_coefficient : rhoF 132 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq132_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq132_cross
theorem freq132_negative : -rhoF 132 = (0 / 1 : ℚ) :=
  signed_div freq132_coefficient
theorem freq132_left_shift : (1 / 2 : ℚ) + (133 : ℚ) / 32 = (149 / 32 : ℚ) :=
  (half_shift 133).trans (shift_eq_div 16 133 149 32 (by decide +kernel) (by decide +kernel))
theorem freq132_right_shift : (1 / 2 : ℚ) + (132 : ℚ) / 32 = (37 / 8 : ℚ) :=
  (half_shift 132).trans (shift_eq_div 16 132 37 8 (by decide +kernel) (by decide +kernel))
theorem freq132_pair : ([(-rhoF 132, 1 / 2 + ((132 + 1 : ℕ) : ℚ) / 32), (rhoF 132, 1 / 2 + (132 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (149 / 32 : ℚ)), ((0 / 1 : ℚ), (37 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq132_negative freq132_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq132_coefficient freq132_right_shift) rfl)

theorem freq133_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 133 0 = (0 : ℕ) := by decide +kernel
theorem freq133_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq133_coefficient : rhoF 133 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq133_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq133_cross
theorem freq133_negative : -rhoF 133 = (0 / 1 : ℚ) :=
  signed_div freq133_coefficient
theorem freq133_left_shift : (1 / 2 : ℚ) + (134 : ℚ) / 32 = (75 / 16 : ℚ) :=
  (half_shift 134).trans (shift_eq_div 16 134 75 16 (by decide +kernel) (by decide +kernel))
theorem freq133_right_shift : (1 / 2 : ℚ) + (133 : ℚ) / 32 = (149 / 32 : ℚ) :=
  (half_shift 133).trans (shift_eq_div 16 133 149 32 (by decide +kernel) (by decide +kernel))
theorem freq133_pair : ([(-rhoF 133, 1 / 2 + ((133 + 1 : ℕ) : ℚ) / 32), (rhoF 133, 1 / 2 + (133 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (75 / 16 : ℚ)), ((0 / 1 : ℚ), (149 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq133_negative freq133_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq133_coefficient freq133_right_shift) rfl)

theorem freq134_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 134 0 = (0 : ℕ) := by decide +kernel
theorem freq134_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq134_coefficient : rhoF 134 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq134_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq134_cross
theorem freq134_negative : -rhoF 134 = (0 / 1 : ℚ) :=
  signed_div freq134_coefficient
theorem freq134_left_shift : (1 / 2 : ℚ) + (135 : ℚ) / 32 = (151 / 32 : ℚ) :=
  (half_shift 135).trans (shift_eq_div 16 135 151 32 (by decide +kernel) (by decide +kernel))
theorem freq134_right_shift : (1 / 2 : ℚ) + (134 : ℚ) / 32 = (75 / 16 : ℚ) :=
  (half_shift 134).trans (shift_eq_div 16 134 75 16 (by decide +kernel) (by decide +kernel))
theorem freq134_pair : ([(-rhoF 134, 1 / 2 + ((134 + 1 : ℕ) : ℚ) / 32), (rhoF 134, 1 / 2 + (134 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (151 / 32 : ℚ)), ((0 / 1 : ℚ), (75 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq134_negative freq134_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq134_coefficient freq134_right_shift) rfl)

theorem freq135_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 135 0 = (0 : ℕ) := by decide +kernel
theorem freq135_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq135_coefficient : rhoF 135 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq135_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq135_cross
theorem freq135_negative : -rhoF 135 = (0 / 1 : ℚ) :=
  signed_div freq135_coefficient
theorem freq135_left_shift : (1 / 2 : ℚ) + (136 : ℚ) / 32 = (19 / 4 : ℚ) :=
  (half_shift 136).trans (shift_eq_div 16 136 19 4 (by decide +kernel) (by decide +kernel))
theorem freq135_right_shift : (1 / 2 : ℚ) + (135 : ℚ) / 32 = (151 / 32 : ℚ) :=
  (half_shift 135).trans (shift_eq_div 16 135 151 32 (by decide +kernel) (by decide +kernel))
theorem freq135_pair : ([(-rhoF 135, 1 / 2 + ((135 + 1 : ℕ) : ℚ) / 32), (rhoF 135, 1 / 2 + (135 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (19 / 4 : ℚ)), ((0 / 1 : ℚ), (151 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq135_negative freq135_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq135_coefficient freq135_right_shift) rfl)

theorem freq136_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 136 0 = (0 : ℕ) := by decide +kernel
theorem freq136_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq136_coefficient : rhoF 136 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq136_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq136_cross
theorem freq136_negative : -rhoF 136 = (0 / 1 : ℚ) :=
  signed_div freq136_coefficient
theorem freq136_left_shift : (1 / 2 : ℚ) + (137 : ℚ) / 32 = (153 / 32 : ℚ) :=
  (half_shift 137).trans (shift_eq_div 16 137 153 32 (by decide +kernel) (by decide +kernel))
theorem freq136_right_shift : (1 / 2 : ℚ) + (136 : ℚ) / 32 = (19 / 4 : ℚ) :=
  (half_shift 136).trans (shift_eq_div 16 136 19 4 (by decide +kernel) (by decide +kernel))
theorem freq136_pair : ([(-rhoF 136, 1 / 2 + ((136 + 1 : ℕ) : ℚ) / 32), (rhoF 136, 1 / 2 + (136 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (153 / 32 : ℚ)), ((0 / 1 : ℚ), (19 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq136_negative freq136_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq136_coefficient freq136_right_shift) rfl)

theorem freq137_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 137 0 = (0 : ℕ) := by decide +kernel
theorem freq137_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq137_coefficient : rhoF 137 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq137_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq137_cross
theorem freq137_negative : -rhoF 137 = (0 / 1 : ℚ) :=
  signed_div freq137_coefficient
theorem freq137_left_shift : (1 / 2 : ℚ) + (138 : ℚ) / 32 = (77 / 16 : ℚ) :=
  (half_shift 138).trans (shift_eq_div 16 138 77 16 (by decide +kernel) (by decide +kernel))
theorem freq137_right_shift : (1 / 2 : ℚ) + (137 : ℚ) / 32 = (153 / 32 : ℚ) :=
  (half_shift 137).trans (shift_eq_div 16 137 153 32 (by decide +kernel) (by decide +kernel))
theorem freq137_pair : ([(-rhoF 137, 1 / 2 + ((137 + 1 : ℕ) : ℚ) / 32), (rhoF 137, 1 / 2 + (137 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (77 / 16 : ℚ)), ((0 / 1 : ℚ), (153 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq137_negative freq137_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq137_coefficient freq137_right_shift) rfl)

theorem freq138_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 138 0 = (0 : ℕ) := by decide +kernel
theorem freq138_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq138_coefficient : rhoF 138 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq138_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq138_cross
theorem freq138_negative : -rhoF 138 = (0 / 1 : ℚ) :=
  signed_div freq138_coefficient
theorem freq138_left_shift : (1 / 2 : ℚ) + (139 : ℚ) / 32 = (155 / 32 : ℚ) :=
  (half_shift 139).trans (shift_eq_div 16 139 155 32 (by decide +kernel) (by decide +kernel))
theorem freq138_right_shift : (1 / 2 : ℚ) + (138 : ℚ) / 32 = (77 / 16 : ℚ) :=
  (half_shift 138).trans (shift_eq_div 16 138 77 16 (by decide +kernel) (by decide +kernel))
theorem freq138_pair : ([(-rhoF 138, 1 / 2 + ((138 + 1 : ℕ) : ℚ) / 32), (rhoF 138, 1 / 2 + (138 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (155 / 32 : ℚ)), ((0 / 1 : ℚ), (77 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq138_negative freq138_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq138_coefficient freq138_right_shift) rfl)

theorem freq139_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 139 0 = (0 : ℕ) := by decide +kernel
theorem freq139_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq139_coefficient : rhoF 139 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq139_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq139_cross
theorem freq139_negative : -rhoF 139 = (0 / 1 : ℚ) :=
  signed_div freq139_coefficient
theorem freq139_left_shift : (1 / 2 : ℚ) + (140 : ℚ) / 32 = (39 / 8 : ℚ) :=
  (half_shift 140).trans (shift_eq_div 16 140 39 8 (by decide +kernel) (by decide +kernel))
theorem freq139_right_shift : (1 / 2 : ℚ) + (139 : ℚ) / 32 = (155 / 32 : ℚ) :=
  (half_shift 139).trans (shift_eq_div 16 139 155 32 (by decide +kernel) (by decide +kernel))
theorem freq139_pair : ([(-rhoF 139, 1 / 2 + ((139 + 1 : ℕ) : ℚ) / 32), (rhoF 139, 1 / 2 + (139 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (39 / 8 : ℚ)), ((0 / 1 : ℚ), (155 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq139_negative freq139_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq139_coefficient freq139_right_shift) rfl)

theorem freq140_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 140 0 = (0 : ℕ) := by decide +kernel
theorem freq140_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq140_coefficient : rhoF 140 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq140_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq140_cross
theorem freq140_negative : -rhoF 140 = (0 / 1 : ℚ) :=
  signed_div freq140_coefficient
theorem freq140_left_shift : (1 / 2 : ℚ) + (141 : ℚ) / 32 = (157 / 32 : ℚ) :=
  (half_shift 141).trans (shift_eq_div 16 141 157 32 (by decide +kernel) (by decide +kernel))
theorem freq140_right_shift : (1 / 2 : ℚ) + (140 : ℚ) / 32 = (39 / 8 : ℚ) :=
  (half_shift 140).trans (shift_eq_div 16 140 39 8 (by decide +kernel) (by decide +kernel))
theorem freq140_pair : ([(-rhoF 140, 1 / 2 + ((140 + 1 : ℕ) : ℚ) / 32), (rhoF 140, 1 / 2 + (140 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (157 / 32 : ℚ)), ((0 / 1 : ℚ), (39 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq140_negative freq140_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq140_coefficient freq140_right_shift) rfl)

theorem freq141_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 141 0 = (0 : ℕ) := by decide +kernel
theorem freq141_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq141_coefficient : rhoF 141 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq141_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq141_cross
theorem freq141_negative : -rhoF 141 = (0 / 1 : ℚ) :=
  signed_div freq141_coefficient
theorem freq141_left_shift : (1 / 2 : ℚ) + (142 : ℚ) / 32 = (79 / 16 : ℚ) :=
  (half_shift 142).trans (shift_eq_div 16 142 79 16 (by decide +kernel) (by decide +kernel))
theorem freq141_right_shift : (1 / 2 : ℚ) + (141 : ℚ) / 32 = (157 / 32 : ℚ) :=
  (half_shift 141).trans (shift_eq_div 16 141 157 32 (by decide +kernel) (by decide +kernel))
theorem freq141_pair : ([(-rhoF 141, 1 / 2 + ((141 + 1 : ℕ) : ℚ) / 32), (rhoF 141, 1 / 2 + (141 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (79 / 16 : ℚ)), ((0 / 1 : ℚ), (157 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq141_negative freq141_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq141_coefficient freq141_right_shift) rfl)

theorem freq142_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 142 0 = (0 : ℕ) := by decide +kernel
theorem freq142_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq142_coefficient : rhoF 142 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq142_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq142_cross
theorem freq142_negative : -rhoF 142 = (0 / 1 : ℚ) :=
  signed_div freq142_coefficient
theorem freq142_left_shift : (1 / 2 : ℚ) + (143 : ℚ) / 32 = (159 / 32 : ℚ) :=
  (half_shift 143).trans (shift_eq_div 16 143 159 32 (by decide +kernel) (by decide +kernel))
theorem freq142_right_shift : (1 / 2 : ℚ) + (142 : ℚ) / 32 = (79 / 16 : ℚ) :=
  (half_shift 142).trans (shift_eq_div 16 142 79 16 (by decide +kernel) (by decide +kernel))
theorem freq142_pair : ([(-rhoF 142, 1 / 2 + ((142 + 1 : ℕ) : ℚ) / 32), (rhoF 142, 1 / 2 + (142 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (159 / 32 : ℚ)), ((0 / 1 : ℚ), (79 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq142_negative freq142_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq142_coefficient freq142_right_shift) rfl)

theorem freq143_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 143 0 = (0 : ℕ) := by decide +kernel
theorem freq143_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq143_coefficient : rhoF 143 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq143_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq143_cross
theorem freq143_negative : -rhoF 143 = (0 / 1 : ℚ) :=
  signed_div freq143_coefficient
theorem freq143_left_shift : (1 / 2 : ℚ) + (144 : ℚ) / 32 = (5 / 1 : ℚ) :=
  (half_shift 144).trans (shift_eq_div 16 144 5 1 (by decide +kernel) (by decide +kernel))
theorem freq143_right_shift : (1 / 2 : ℚ) + (143 : ℚ) / 32 = (159 / 32 : ℚ) :=
  (half_shift 143).trans (shift_eq_div 16 143 159 32 (by decide +kernel) (by decide +kernel))
theorem freq143_pair : ([(-rhoF 143, 1 / 2 + ((143 + 1 : ℕ) : ℚ) / 32), (rhoF 143, 1 / 2 + (143 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (5 / 1 : ℚ)), ((0 / 1 : ℚ), (159 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq143_negative freq143_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq143_coefficient freq143_right_shift) rfl)

theorem freq144_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 144 0 = (0 : ℕ) := by decide +kernel
theorem freq144_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq144_coefficient : rhoF 144 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq144_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq144_cross
theorem freq144_negative : -rhoF 144 = (0 / 1 : ℚ) :=
  signed_div freq144_coefficient
theorem freq144_left_shift : (1 / 2 : ℚ) + (145 : ℚ) / 32 = (161 / 32 : ℚ) :=
  (half_shift 145).trans (shift_eq_div 16 145 161 32 (by decide +kernel) (by decide +kernel))
theorem freq144_right_shift : (1 / 2 : ℚ) + (144 : ℚ) / 32 = (5 / 1 : ℚ) :=
  (half_shift 144).trans (shift_eq_div 16 144 5 1 (by decide +kernel) (by decide +kernel))
theorem freq144_pair : ([(-rhoF 144, 1 / 2 + ((144 + 1 : ℕ) : ℚ) / 32), (rhoF 144, 1 / 2 + (144 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (161 / 32 : ℚ)), ((0 / 1 : ℚ), (5 / 1 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq144_negative freq144_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq144_coefficient freq144_right_shift) rfl)

theorem freq145_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 145 0 = (0 : ℕ) := by decide +kernel
theorem freq145_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq145_coefficient : rhoF 145 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq145_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq145_cross
theorem freq145_negative : -rhoF 145 = (0 / 1 : ℚ) :=
  signed_div freq145_coefficient
theorem freq145_left_shift : (1 / 2 : ℚ) + (146 : ℚ) / 32 = (81 / 16 : ℚ) :=
  (half_shift 146).trans (shift_eq_div 16 146 81 16 (by decide +kernel) (by decide +kernel))
theorem freq145_right_shift : (1 / 2 : ℚ) + (145 : ℚ) / 32 = (161 / 32 : ℚ) :=
  (half_shift 145).trans (shift_eq_div 16 145 161 32 (by decide +kernel) (by decide +kernel))
theorem freq145_pair : ([(-rhoF 145, 1 / 2 + ((145 + 1 : ℕ) : ℚ) / 32), (rhoF 145, 1 / 2 + (145 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (81 / 16 : ℚ)), ((0 / 1 : ℚ), (161 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq145_negative freq145_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq145_coefficient freq145_right_shift) rfl)

theorem freq146_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 146 0 = (0 : ℕ) := by decide +kernel
theorem freq146_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq146_coefficient : rhoF 146 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq146_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq146_cross
theorem freq146_negative : -rhoF 146 = (0 / 1 : ℚ) :=
  signed_div freq146_coefficient
theorem freq146_left_shift : (1 / 2 : ℚ) + (147 : ℚ) / 32 = (163 / 32 : ℚ) :=
  (half_shift 147).trans (shift_eq_div 16 147 163 32 (by decide +kernel) (by decide +kernel))
theorem freq146_right_shift : (1 / 2 : ℚ) + (146 : ℚ) / 32 = (81 / 16 : ℚ) :=
  (half_shift 146).trans (shift_eq_div 16 146 81 16 (by decide +kernel) (by decide +kernel))
theorem freq146_pair : ([(-rhoF 146, 1 / 2 + ((146 + 1 : ℕ) : ℚ) / 32), (rhoF 146, 1 / 2 + (146 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (163 / 32 : ℚ)), ((0 / 1 : ℚ), (81 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq146_negative freq146_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq146_coefficient freq146_right_shift) rfl)

theorem freq147_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 147 0 = (0 : ℕ) := by decide +kernel
theorem freq147_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq147_coefficient : rhoF 147 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq147_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq147_cross
theorem freq147_negative : -rhoF 147 = (0 / 1 : ℚ) :=
  signed_div freq147_coefficient
theorem freq147_left_shift : (1 / 2 : ℚ) + (148 : ℚ) / 32 = (41 / 8 : ℚ) :=
  (half_shift 148).trans (shift_eq_div 16 148 41 8 (by decide +kernel) (by decide +kernel))
theorem freq147_right_shift : (1 / 2 : ℚ) + (147 : ℚ) / 32 = (163 / 32 : ℚ) :=
  (half_shift 147).trans (shift_eq_div 16 147 163 32 (by decide +kernel) (by decide +kernel))
theorem freq147_pair : ([(-rhoF 147, 1 / 2 + ((147 + 1 : ℕ) : ℚ) / 32), (rhoF 147, 1 / 2 + (147 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (41 / 8 : ℚ)), ((0 / 1 : ℚ), (163 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq147_negative freq147_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq147_coefficient freq147_right_shift) rfl)

theorem freq148_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 148 0 = (0 : ℕ) := by decide +kernel
theorem freq148_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq148_coefficient : rhoF 148 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq148_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq148_cross
theorem freq148_negative : -rhoF 148 = (0 / 1 : ℚ) :=
  signed_div freq148_coefficient
theorem freq148_left_shift : (1 / 2 : ℚ) + (149 : ℚ) / 32 = (165 / 32 : ℚ) :=
  (half_shift 149).trans (shift_eq_div 16 149 165 32 (by decide +kernel) (by decide +kernel))
theorem freq148_right_shift : (1 / 2 : ℚ) + (148 : ℚ) / 32 = (41 / 8 : ℚ) :=
  (half_shift 148).trans (shift_eq_div 16 148 41 8 (by decide +kernel) (by decide +kernel))
theorem freq148_pair : ([(-rhoF 148, 1 / 2 + ((148 + 1 : ℕ) : ℚ) / 32), (rhoF 148, 1 / 2 + (148 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (165 / 32 : ℚ)), ((0 / 1 : ℚ), (41 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq148_negative freq148_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq148_coefficient freq148_right_shift) rfl)

theorem freq149_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 149 0 = (0 : ℕ) := by decide +kernel
theorem freq149_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq149_coefficient : rhoF 149 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq149_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq149_cross
theorem freq149_negative : -rhoF 149 = (0 / 1 : ℚ) :=
  signed_div freq149_coefficient
theorem freq149_left_shift : (1 / 2 : ℚ) + (150 : ℚ) / 32 = (83 / 16 : ℚ) :=
  (half_shift 150).trans (shift_eq_div 16 150 83 16 (by decide +kernel) (by decide +kernel))
theorem freq149_right_shift : (1 / 2 : ℚ) + (149 : ℚ) / 32 = (165 / 32 : ℚ) :=
  (half_shift 149).trans (shift_eq_div 16 149 165 32 (by decide +kernel) (by decide +kernel))
theorem freq149_pair : ([(-rhoF 149, 1 / 2 + ((149 + 1 : ℕ) : ℚ) / 32), (rhoF 149, 1 / 2 + (149 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (83 / 16 : ℚ)), ((0 / 1 : ℚ), (165 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq149_negative freq149_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq149_coefficient freq149_right_shift) rfl)

theorem freq150_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 150 0 = (0 : ℕ) := by decide +kernel
theorem freq150_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq150_coefficient : rhoF 150 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq150_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq150_cross
theorem freq150_negative : -rhoF 150 = (0 / 1 : ℚ) :=
  signed_div freq150_coefficient
theorem freq150_left_shift : (1 / 2 : ℚ) + (151 : ℚ) / 32 = (167 / 32 : ℚ) :=
  (half_shift 151).trans (shift_eq_div 16 151 167 32 (by decide +kernel) (by decide +kernel))
theorem freq150_right_shift : (1 / 2 : ℚ) + (150 : ℚ) / 32 = (83 / 16 : ℚ) :=
  (half_shift 150).trans (shift_eq_div 16 150 83 16 (by decide +kernel) (by decide +kernel))
theorem freq150_pair : ([(-rhoF 150, 1 / 2 + ((150 + 1 : ℕ) : ℚ) / 32), (rhoF 150, 1 / 2 + (150 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (167 / 32 : ℚ)), ((0 / 1 : ℚ), (83 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq150_negative freq150_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq150_coefficient freq150_right_shift) rfl)

theorem freq151_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 151 0 = (0 : ℕ) := by decide +kernel
theorem freq151_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq151_coefficient : rhoF 151 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq151_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq151_cross
theorem freq151_negative : -rhoF 151 = (0 / 1 : ℚ) :=
  signed_div freq151_coefficient
theorem freq151_left_shift : (1 / 2 : ℚ) + (152 : ℚ) / 32 = (21 / 4 : ℚ) :=
  (half_shift 152).trans (shift_eq_div 16 152 21 4 (by decide +kernel) (by decide +kernel))
theorem freq151_right_shift : (1 / 2 : ℚ) + (151 : ℚ) / 32 = (167 / 32 : ℚ) :=
  (half_shift 151).trans (shift_eq_div 16 151 167 32 (by decide +kernel) (by decide +kernel))
theorem freq151_pair : ([(-rhoF 151, 1 / 2 + ((151 + 1 : ℕ) : ℚ) / 32), (rhoF 151, 1 / 2 + (151 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (21 / 4 : ℚ)), ((0 / 1 : ℚ), (167 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq151_negative freq151_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq151_coefficient freq151_right_shift) rfl)

theorem freq152_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 152 0 = (0 : ℕ) := by decide +kernel
theorem freq152_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq152_coefficient : rhoF 152 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq152_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq152_cross
theorem freq152_negative : -rhoF 152 = (0 / 1 : ℚ) :=
  signed_div freq152_coefficient
theorem freq152_left_shift : (1 / 2 : ℚ) + (153 : ℚ) / 32 = (169 / 32 : ℚ) :=
  (half_shift 153).trans (shift_eq_div 16 153 169 32 (by decide +kernel) (by decide +kernel))
theorem freq152_right_shift : (1 / 2 : ℚ) + (152 : ℚ) / 32 = (21 / 4 : ℚ) :=
  (half_shift 152).trans (shift_eq_div 16 152 21 4 (by decide +kernel) (by decide +kernel))
theorem freq152_pair : ([(-rhoF 152, 1 / 2 + ((152 + 1 : ℕ) : ℚ) / 32), (rhoF 152, 1 / 2 + (152 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (169 / 32 : ℚ)), ((0 / 1 : ℚ), (21 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq152_negative freq152_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq152_coefficient freq152_right_shift) rfl)

theorem freq153_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 153 0 = (0 : ℕ) := by decide +kernel
theorem freq153_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq153_coefficient : rhoF 153 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq153_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq153_cross
theorem freq153_negative : -rhoF 153 = (0 / 1 : ℚ) :=
  signed_div freq153_coefficient
theorem freq153_left_shift : (1 / 2 : ℚ) + (154 : ℚ) / 32 = (85 / 16 : ℚ) :=
  (half_shift 154).trans (shift_eq_div 16 154 85 16 (by decide +kernel) (by decide +kernel))
theorem freq153_right_shift : (1 / 2 : ℚ) + (153 : ℚ) / 32 = (169 / 32 : ℚ) :=
  (half_shift 153).trans (shift_eq_div 16 153 169 32 (by decide +kernel) (by decide +kernel))
theorem freq153_pair : ([(-rhoF 153, 1 / 2 + ((153 + 1 : ℕ) : ℚ) / 32), (rhoF 153, 1 / 2 + (153 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (85 / 16 : ℚ)), ((0 / 1 : ℚ), (169 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq153_negative freq153_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq153_coefficient freq153_right_shift) rfl)

theorem freq154_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 154 0 = (0 : ℕ) := by decide +kernel
theorem freq154_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq154_coefficient : rhoF 154 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq154_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq154_cross
theorem freq154_negative : -rhoF 154 = (0 / 1 : ℚ) :=
  signed_div freq154_coefficient
theorem freq154_left_shift : (1 / 2 : ℚ) + (155 : ℚ) / 32 = (171 / 32 : ℚ) :=
  (half_shift 155).trans (shift_eq_div 16 155 171 32 (by decide +kernel) (by decide +kernel))
theorem freq154_right_shift : (1 / 2 : ℚ) + (154 : ℚ) / 32 = (85 / 16 : ℚ) :=
  (half_shift 154).trans (shift_eq_div 16 154 85 16 (by decide +kernel) (by decide +kernel))
theorem freq154_pair : ([(-rhoF 154, 1 / 2 + ((154 + 1 : ℕ) : ℚ) / 32), (rhoF 154, 1 / 2 + (154 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (171 / 32 : ℚ)), ((0 / 1 : ℚ), (85 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq154_negative freq154_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq154_coefficient freq154_right_shift) rfl)

theorem freq155_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 155 0 = (0 : ℕ) := by decide +kernel
theorem freq155_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq155_coefficient : rhoF 155 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq155_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq155_cross
theorem freq155_negative : -rhoF 155 = (0 / 1 : ℚ) :=
  signed_div freq155_coefficient
theorem freq155_left_shift : (1 / 2 : ℚ) + (156 : ℚ) / 32 = (43 / 8 : ℚ) :=
  (half_shift 156).trans (shift_eq_div 16 156 43 8 (by decide +kernel) (by decide +kernel))
theorem freq155_right_shift : (1 / 2 : ℚ) + (155 : ℚ) / 32 = (171 / 32 : ℚ) :=
  (half_shift 155).trans (shift_eq_div 16 155 171 32 (by decide +kernel) (by decide +kernel))
theorem freq155_pair : ([(-rhoF 155, 1 / 2 + ((155 + 1 : ℕ) : ℚ) / 32), (rhoF 155, 1 / 2 + (155 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (43 / 8 : ℚ)), ((0 / 1 : ℚ), (171 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq155_negative freq155_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq155_coefficient freq155_right_shift) rfl)

theorem freq156_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 156 0 = (0 : ℕ) := by decide +kernel
theorem freq156_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq156_coefficient : rhoF 156 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq156_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq156_cross
theorem freq156_negative : -rhoF 156 = (0 / 1 : ℚ) :=
  signed_div freq156_coefficient
theorem freq156_left_shift : (1 / 2 : ℚ) + (157 : ℚ) / 32 = (173 / 32 : ℚ) :=
  (half_shift 157).trans (shift_eq_div 16 157 173 32 (by decide +kernel) (by decide +kernel))
theorem freq156_right_shift : (1 / 2 : ℚ) + (156 : ℚ) / 32 = (43 / 8 : ℚ) :=
  (half_shift 156).trans (shift_eq_div 16 156 43 8 (by decide +kernel) (by decide +kernel))
theorem freq156_pair : ([(-rhoF 156, 1 / 2 + ((156 + 1 : ℕ) : ℚ) / 32), (rhoF 156, 1 / 2 + (156 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (173 / 32 : ℚ)), ((0 / 1 : ℚ), (43 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq156_negative freq156_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq156_coefficient freq156_right_shift) rfl)

theorem freq157_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 157 0 = (0 : ℕ) := by decide +kernel
theorem freq157_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq157_coefficient : rhoF 157 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq157_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq157_cross
theorem freq157_negative : -rhoF 157 = (0 / 1 : ℚ) :=
  signed_div freq157_coefficient
theorem freq157_left_shift : (1 / 2 : ℚ) + (158 : ℚ) / 32 = (87 / 16 : ℚ) :=
  (half_shift 158).trans (shift_eq_div 16 158 87 16 (by decide +kernel) (by decide +kernel))
theorem freq157_right_shift : (1 / 2 : ℚ) + (157 : ℚ) / 32 = (173 / 32 : ℚ) :=
  (half_shift 157).trans (shift_eq_div 16 157 173 32 (by decide +kernel) (by decide +kernel))
theorem freq157_pair : ([(-rhoF 157, 1 / 2 + ((157 + 1 : ℕ) : ℚ) / 32), (rhoF 157, 1 / 2 + (157 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (87 / 16 : ℚ)), ((0 / 1 : ℚ), (173 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq157_negative freq157_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq157_coefficient freq157_right_shift) rfl)

theorem freq158_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 158 0 = (0 : ℕ) := by decide +kernel
theorem freq158_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq158_coefficient : rhoF 158 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq158_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq158_cross
theorem freq158_negative : -rhoF 158 = (0 / 1 : ℚ) :=
  signed_div freq158_coefficient
theorem freq158_left_shift : (1 / 2 : ℚ) + (159 : ℚ) / 32 = (175 / 32 : ℚ) :=
  (half_shift 159).trans (shift_eq_div 16 159 175 32 (by decide +kernel) (by decide +kernel))
theorem freq158_right_shift : (1 / 2 : ℚ) + (158 : ℚ) / 32 = (87 / 16 : ℚ) :=
  (half_shift 158).trans (shift_eq_div 16 158 87 16 (by decide +kernel) (by decide +kernel))
theorem freq158_pair : ([(-rhoF 158, 1 / 2 + ((158 + 1 : ℕ) : ℚ) / 32), (rhoF 158, 1 / 2 + (158 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (175 / 32 : ℚ)), ((0 / 1 : ℚ), (87 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq158_negative freq158_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq158_coefficient freq158_right_shift) rfl)

theorem freq159_mass : Li2Lean.P0.ConfigData.frequencyMassUnits.getD 159 0 = (0 : ℕ) := by decide +kernel
theorem freq159_cross : (32 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem freq159_coefficient : rhoF 159 = (0 / 1 : ℚ) := by
  unfold rhoF
  rw [freq159_mass]
  exact scalar_eq_div 32 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) freq159_cross
theorem freq159_negative : -rhoF 159 = (0 / 1 : ℚ) :=
  signed_div freq159_coefficient
theorem freq159_left_shift : (1 / 2 : ℚ) + (160 : ℚ) / 32 = (11 / 2 : ℚ) :=
  (half_shift 160).trans (shift_eq_div 16 160 11 2 (by decide +kernel) (by decide +kernel))
theorem freq159_right_shift : (1 / 2 : ℚ) + (159 : ℚ) / 32 = (175 / 32 : ℚ) :=
  (half_shift 159).trans (shift_eq_div 16 159 175 32 (by decide +kernel) (by decide +kernel))
theorem freq159_pair : ([(-rhoF 159, 1 / 2 + ((159 + 1 : ℕ) : ℚ) / 32), (rhoF 159, 1 / 2 + (159 : ℚ) / 32)] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (11 / 2 : ℚ)), ((0 / 1 : ℚ), (175 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk freq159_negative freq159_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk freq159_coefficient freq159_right_shift) rfl)

theorem pin000_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 0 0 = (1 : ℕ) := by decide +kernel
theorem pin000_cross : (64 : ℤ) * 1 * 15625000000 = 1 * 1000000000000 := by decide +kernel
theorem pin000_coefficient : 2 * rhoP 0 = (1 / 15625000000 : ℚ) := by
  unfold rhoP
  rw [pin000_mass]
  exact doubled_eq_div 1 1000000000000 15625000000 1 (by decide +kernel) (by decide +kernel) pin000_cross
theorem pin000_negative : -2 * rhoP 0 = (-1 / 15625000000 : ℚ) :=
  negative_doubled pin000_coefficient
theorem pin000_left_positive_shift : (1 / 4 : ℚ) + (0 : ℚ) / 32 = (1 / 4 : ℚ) :=
  (quarter_shift 0).trans (shift_eq_div 8 0 1 4 (by decide +kernel) (by decide +kernel))
theorem pin000_left_shift : -((1 / 4 : ℚ) + (0 : ℚ) / 32) = (-1 / 4 : ℚ) :=
  signed_div pin000_left_positive_shift
theorem pin000_right_positive_shift : (1 / 4 : ℚ) + (1 : ℚ) / 32 = (9 / 32 : ℚ) :=
  (quarter_shift 1).trans (shift_eq_div 8 1 9 32 (by decide +kernel) (by decide +kernel))
theorem pin000_right_shift : -((1 / 4 : ℚ) + (1 : ℚ) / 32) = (-9 / 32 : ℚ) :=
  signed_div pin000_right_positive_shift
theorem pin000_pair : ([(-2 * rhoP 0, -(1 / 4 + (0 : ℚ) / 32)), (2 * rhoP 0, -(1 / 4 + ((0 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-1 / 15625000000 : ℚ), (-1 / 4 : ℚ)), ((1 / 15625000000 : ℚ), (-9 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin000_negative pin000_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin000_coefficient pin000_right_shift) rfl)

theorem pin001_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 1 0 = (0 : ℕ) := by decide +kernel
theorem pin001_cross : (64 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem pin001_coefficient : 2 * rhoP 1 = (0 / 1 : ℚ) := by
  unfold rhoP
  rw [pin001_mass]
  exact doubled_eq_div 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) pin001_cross
theorem pin001_negative : -2 * rhoP 1 = (0 / 1 : ℚ) :=
  negative_doubled pin001_coefficient
theorem pin001_left_positive_shift : (1 / 4 : ℚ) + (1 : ℚ) / 32 = (9 / 32 : ℚ) :=
  (quarter_shift 1).trans (shift_eq_div 8 1 9 32 (by decide +kernel) (by decide +kernel))
theorem pin001_left_shift : -((1 / 4 : ℚ) + (1 : ℚ) / 32) = (-9 / 32 : ℚ) :=
  signed_div pin001_left_positive_shift
theorem pin001_right_positive_shift : (1 / 4 : ℚ) + (2 : ℚ) / 32 = (5 / 16 : ℚ) :=
  (quarter_shift 2).trans (shift_eq_div 8 2 5 16 (by decide +kernel) (by decide +kernel))
theorem pin001_right_shift : -((1 / 4 : ℚ) + (2 : ℚ) / 32) = (-5 / 16 : ℚ) :=
  signed_div pin001_right_positive_shift
theorem pin001_pair : ([(-2 * rhoP 1, -(1 / 4 + (1 : ℚ) / 32)), (2 * rhoP 1, -(1 / 4 + ((1 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (-9 / 32 : ℚ)), ((0 / 1 : ℚ), (-5 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin001_negative pin001_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin001_coefficient pin001_right_shift) rfl)

theorem pin002_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 2 0 = (0 : ℕ) := by decide +kernel
theorem pin002_cross : (64 : ℤ) * 0 * 1 = 0 * 1000000000000 := by decide +kernel
theorem pin002_coefficient : 2 * rhoP 2 = (0 / 1 : ℚ) := by
  unfold rhoP
  rw [pin002_mass]
  exact doubled_eq_div 0 1000000000000 1 0 (by decide +kernel) (by decide +kernel) pin002_cross
theorem pin002_negative : -2 * rhoP 2 = (0 / 1 : ℚ) :=
  negative_doubled pin002_coefficient
theorem pin002_left_positive_shift : (1 / 4 : ℚ) + (2 : ℚ) / 32 = (5 / 16 : ℚ) :=
  (quarter_shift 2).trans (shift_eq_div 8 2 5 16 (by decide +kernel) (by decide +kernel))
theorem pin002_left_shift : -((1 / 4 : ℚ) + (2 : ℚ) / 32) = (-5 / 16 : ℚ) :=
  signed_div pin002_left_positive_shift
theorem pin002_right_positive_shift : (1 / 4 : ℚ) + (3 : ℚ) / 32 = (11 / 32 : ℚ) :=
  (quarter_shift 3).trans (shift_eq_div 8 3 11 32 (by decide +kernel) (by decide +kernel))
theorem pin002_right_shift : -((1 / 4 : ℚ) + (3 : ℚ) / 32) = (-11 / 32 : ℚ) :=
  signed_div pin002_right_positive_shift
theorem pin002_pair : ([(-2 * rhoP 2, -(1 / 4 + (2 : ℚ) / 32)), (2 * rhoP 2, -(1 / 4 + ((2 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((0 / 1 : ℚ), (-5 / 16 : ℚ)), ((0 / 1 : ℚ), (-11 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin002_negative pin002_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin002_coefficient pin002_right_shift) rfl)

theorem pin003_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 3 0 = (3305377458 : ℕ) := by decide +kernel
theorem pin003_cross : (64 : ℤ) * 3305377458 * 7812500000 = 1652688729 * 1000000000000 := by decide +kernel
theorem pin003_coefficient : 2 * rhoP 3 = (1652688729 / 7812500000 : ℚ) := by
  unfold rhoP
  rw [pin003_mass]
  exact doubled_eq_div 3305377458 1000000000000 7812500000 1652688729 (by decide +kernel) (by decide +kernel) pin003_cross
theorem pin003_negative : -2 * rhoP 3 = (-1652688729 / 7812500000 : ℚ) :=
  negative_doubled pin003_coefficient
theorem pin003_left_positive_shift : (1 / 4 : ℚ) + (3 : ℚ) / 32 = (11 / 32 : ℚ) :=
  (quarter_shift 3).trans (shift_eq_div 8 3 11 32 (by decide +kernel) (by decide +kernel))
theorem pin003_left_shift : -((1 / 4 : ℚ) + (3 : ℚ) / 32) = (-11 / 32 : ℚ) :=
  signed_div pin003_left_positive_shift
theorem pin003_right_positive_shift : (1 / 4 : ℚ) + (4 : ℚ) / 32 = (3 / 8 : ℚ) :=
  (quarter_shift 4).trans (shift_eq_div 8 4 3 8 (by decide +kernel) (by decide +kernel))
theorem pin003_right_shift : -((1 / 4 : ℚ) + (4 : ℚ) / 32) = (-3 / 8 : ℚ) :=
  signed_div pin003_right_positive_shift
theorem pin003_pair : ([(-2 * rhoP 3, -(1 / 4 + (3 : ℚ) / 32)), (2 * rhoP 3, -(1 / 4 + ((3 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-1652688729 / 7812500000 : ℚ), (-11 / 32 : ℚ)), ((1652688729 / 7812500000 : ℚ), (-3 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin003_negative pin003_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin003_coefficient pin003_right_shift) rfl)

theorem pin004_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 4 0 = (11176491800 : ℕ) := by decide +kernel
theorem pin004_cross : (64 : ℤ) * 11176491800 * 78125000 = 55882459 * 1000000000000 := by decide +kernel
theorem pin004_coefficient : 2 * rhoP 4 = (55882459 / 78125000 : ℚ) := by
  unfold rhoP
  rw [pin004_mass]
  exact doubled_eq_div 11176491800 1000000000000 78125000 55882459 (by decide +kernel) (by decide +kernel) pin004_cross
theorem pin004_negative : -2 * rhoP 4 = (-55882459 / 78125000 : ℚ) :=
  negative_doubled pin004_coefficient
theorem pin004_left_positive_shift : (1 / 4 : ℚ) + (4 : ℚ) / 32 = (3 / 8 : ℚ) :=
  (quarter_shift 4).trans (shift_eq_div 8 4 3 8 (by decide +kernel) (by decide +kernel))
theorem pin004_left_shift : -((1 / 4 : ℚ) + (4 : ℚ) / 32) = (-3 / 8 : ℚ) :=
  signed_div pin004_left_positive_shift
theorem pin004_right_positive_shift : (1 / 4 : ℚ) + (5 : ℚ) / 32 = (13 / 32 : ℚ) :=
  (quarter_shift 5).trans (shift_eq_div 8 5 13 32 (by decide +kernel) (by decide +kernel))
theorem pin004_right_shift : -((1 / 4 : ℚ) + (5 : ℚ) / 32) = (-13 / 32 : ℚ) :=
  signed_div pin004_right_positive_shift
theorem pin004_pair : ([(-2 * rhoP 4, -(1 / 4 + (4 : ℚ) / 32)), (2 * rhoP 4, -(1 / 4 + ((4 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-55882459 / 78125000 : ℚ), (-3 / 8 : ℚ)), ((55882459 / 78125000 : ℚ), (-13 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin004_negative pin004_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin004_coefficient pin004_right_shift) rfl)

theorem pin005_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 5 0 = (13871961963 : ℕ) := by decide +kernel
theorem pin005_cross : (64 : ℤ) * 13871961963 * 15625000000 = 13871961963 * 1000000000000 := by decide +kernel
theorem pin005_coefficient : 2 * rhoP 5 = (13871961963 / 15625000000 : ℚ) := by
  unfold rhoP
  rw [pin005_mass]
  exact doubled_eq_div 13871961963 1000000000000 15625000000 13871961963 (by decide +kernel) (by decide +kernel) pin005_cross
theorem pin005_negative : -2 * rhoP 5 = (-13871961963 / 15625000000 : ℚ) :=
  negative_doubled pin005_coefficient
theorem pin005_left_positive_shift : (1 / 4 : ℚ) + (5 : ℚ) / 32 = (13 / 32 : ℚ) :=
  (quarter_shift 5).trans (shift_eq_div 8 5 13 32 (by decide +kernel) (by decide +kernel))
theorem pin005_left_shift : -((1 / 4 : ℚ) + (5 : ℚ) / 32) = (-13 / 32 : ℚ) :=
  signed_div pin005_left_positive_shift
theorem pin005_right_positive_shift : (1 / 4 : ℚ) + (6 : ℚ) / 32 = (7 / 16 : ℚ) :=
  (quarter_shift 6).trans (shift_eq_div 8 6 7 16 (by decide +kernel) (by decide +kernel))
theorem pin005_right_shift : -((1 / 4 : ℚ) + (6 : ℚ) / 32) = (-7 / 16 : ℚ) :=
  signed_div pin005_right_positive_shift
theorem pin005_pair : ([(-2 * rhoP 5, -(1 / 4 + (5 : ℚ) / 32)), (2 * rhoP 5, -(1 / 4 + ((5 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-13871961963 / 15625000000 : ℚ), (-13 / 32 : ℚ)), ((13871961963 / 15625000000 : ℚ), (-7 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin005_negative pin005_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin005_coefficient pin005_right_shift) rfl)

theorem pin006_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 6 0 = (16108142186 : ℕ) := by decide +kernel
theorem pin006_cross : (64 : ℤ) * 16108142186 * 7812500000 = 8054071093 * 1000000000000 := by decide +kernel
theorem pin006_coefficient : 2 * rhoP 6 = (8054071093 / 7812500000 : ℚ) := by
  unfold rhoP
  rw [pin006_mass]
  exact doubled_eq_div 16108142186 1000000000000 7812500000 8054071093 (by decide +kernel) (by decide +kernel) pin006_cross
theorem pin006_negative : -2 * rhoP 6 = (-8054071093 / 7812500000 : ℚ) :=
  negative_doubled pin006_coefficient
theorem pin006_left_positive_shift : (1 / 4 : ℚ) + (6 : ℚ) / 32 = (7 / 16 : ℚ) :=
  (quarter_shift 6).trans (shift_eq_div 8 6 7 16 (by decide +kernel) (by decide +kernel))
theorem pin006_left_shift : -((1 / 4 : ℚ) + (6 : ℚ) / 32) = (-7 / 16 : ℚ) :=
  signed_div pin006_left_positive_shift
theorem pin006_right_positive_shift : (1 / 4 : ℚ) + (7 : ℚ) / 32 = (15 / 32 : ℚ) :=
  (quarter_shift 7).trans (shift_eq_div 8 7 15 32 (by decide +kernel) (by decide +kernel))
theorem pin006_right_shift : -((1 / 4 : ℚ) + (7 : ℚ) / 32) = (-15 / 32 : ℚ) :=
  signed_div pin006_right_positive_shift
theorem pin006_pair : ([(-2 * rhoP 6, -(1 / 4 + (6 : ℚ) / 32)), (2 * rhoP 6, -(1 / 4 + ((6 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-8054071093 / 7812500000 : ℚ), (-7 / 16 : ℚ)), ((8054071093 / 7812500000 : ℚ), (-15 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin006_negative pin006_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin006_coefficient pin006_right_shift) rfl)

theorem pin007_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 7 0 = (17794370664 : ℕ) := by decide +kernel
theorem pin007_cross : (64 : ℤ) * 17794370664 * 1953125000 = 2224296333 * 1000000000000 := by decide +kernel
theorem pin007_coefficient : 2 * rhoP 7 = (2224296333 / 1953125000 : ℚ) := by
  unfold rhoP
  rw [pin007_mass]
  exact doubled_eq_div 17794370664 1000000000000 1953125000 2224296333 (by decide +kernel) (by decide +kernel) pin007_cross
theorem pin007_negative : -2 * rhoP 7 = (-2224296333 / 1953125000 : ℚ) :=
  negative_doubled pin007_coefficient
theorem pin007_left_positive_shift : (1 / 4 : ℚ) + (7 : ℚ) / 32 = (15 / 32 : ℚ) :=
  (quarter_shift 7).trans (shift_eq_div 8 7 15 32 (by decide +kernel) (by decide +kernel))
theorem pin007_left_shift : -((1 / 4 : ℚ) + (7 : ℚ) / 32) = (-15 / 32 : ℚ) :=
  signed_div pin007_left_positive_shift
theorem pin007_right_positive_shift : (1 / 4 : ℚ) + (8 : ℚ) / 32 = (1 / 2 : ℚ) :=
  (quarter_shift 8).trans (shift_eq_div 8 8 1 2 (by decide +kernel) (by decide +kernel))
theorem pin007_right_shift : -((1 / 4 : ℚ) + (8 : ℚ) / 32) = (-1 / 2 : ℚ) :=
  signed_div pin007_right_positive_shift
theorem pin007_pair : ([(-2 * rhoP 7, -(1 / 4 + (7 : ℚ) / 32)), (2 * rhoP 7, -(1 / 4 + ((7 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2224296333 / 1953125000 : ℚ), (-15 / 32 : ℚ)), ((2224296333 / 1953125000 : ℚ), (-1 / 2 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin007_negative pin007_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin007_coefficient pin007_right_shift) rfl)

theorem pin008_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 8 0 = (19186950079 : ℕ) := by decide +kernel
theorem pin008_cross : (64 : ℤ) * 19186950079 * 15625000000 = 19186950079 * 1000000000000 := by decide +kernel
theorem pin008_coefficient : 2 * rhoP 8 = (19186950079 / 15625000000 : ℚ) := by
  unfold rhoP
  rw [pin008_mass]
  exact doubled_eq_div 19186950079 1000000000000 15625000000 19186950079 (by decide +kernel) (by decide +kernel) pin008_cross
theorem pin008_negative : -2 * rhoP 8 = (-19186950079 / 15625000000 : ℚ) :=
  negative_doubled pin008_coefficient
theorem pin008_left_positive_shift : (1 / 4 : ℚ) + (8 : ℚ) / 32 = (1 / 2 : ℚ) :=
  (quarter_shift 8).trans (shift_eq_div 8 8 1 2 (by decide +kernel) (by decide +kernel))
theorem pin008_left_shift : -((1 / 4 : ℚ) + (8 : ℚ) / 32) = (-1 / 2 : ℚ) :=
  signed_div pin008_left_positive_shift
theorem pin008_right_positive_shift : (1 / 4 : ℚ) + (9 : ℚ) / 32 = (17 / 32 : ℚ) :=
  (quarter_shift 9).trans (shift_eq_div 8 9 17 32 (by decide +kernel) (by decide +kernel))
theorem pin008_right_shift : -((1 / 4 : ℚ) + (9 : ℚ) / 32) = (-17 / 32 : ℚ) :=
  signed_div pin008_right_positive_shift
theorem pin008_pair : ([(-2 * rhoP 8, -(1 / 4 + (8 : ℚ) / 32)), (2 * rhoP 8, -(1 / 4 + ((8 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-19186950079 / 15625000000 : ℚ), (-1 / 2 : ℚ)), ((19186950079 / 15625000000 : ℚ), (-17 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin008_negative pin008_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin008_coefficient pin008_right_shift) rfl)

theorem pin009_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 9 0 = (20373568998 : ℕ) := by decide +kernel
theorem pin009_cross : (64 : ℤ) * 20373568998 * 7812500000 = 10186784499 * 1000000000000 := by decide +kernel
theorem pin009_coefficient : 2 * rhoP 9 = (10186784499 / 7812500000 : ℚ) := by
  unfold rhoP
  rw [pin009_mass]
  exact doubled_eq_div 20373568998 1000000000000 7812500000 10186784499 (by decide +kernel) (by decide +kernel) pin009_cross
theorem pin009_negative : -2 * rhoP 9 = (-10186784499 / 7812500000 : ℚ) :=
  negative_doubled pin009_coefficient
theorem pin009_left_positive_shift : (1 / 4 : ℚ) + (9 : ℚ) / 32 = (17 / 32 : ℚ) :=
  (quarter_shift 9).trans (shift_eq_div 8 9 17 32 (by decide +kernel) (by decide +kernel))
theorem pin009_left_shift : -((1 / 4 : ℚ) + (9 : ℚ) / 32) = (-17 / 32 : ℚ) :=
  signed_div pin009_left_positive_shift
theorem pin009_right_positive_shift : (1 / 4 : ℚ) + (10 : ℚ) / 32 = (9 / 16 : ℚ) :=
  (quarter_shift 10).trans (shift_eq_div 8 10 9 16 (by decide +kernel) (by decide +kernel))
theorem pin009_right_shift : -((1 / 4 : ℚ) + (10 : ℚ) / 32) = (-9 / 16 : ℚ) :=
  signed_div pin009_right_positive_shift
theorem pin009_pair : ([(-2 * rhoP 9, -(1 / 4 + (9 : ℚ) / 32)), (2 * rhoP 9, -(1 / 4 + ((9 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-10186784499 / 7812500000 : ℚ), (-17 / 32 : ℚ)), ((10186784499 / 7812500000 : ℚ), (-9 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin009_negative pin009_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin009_coefficient pin009_right_shift) rfl)

theorem pin010_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 10 0 = (21416611958 : ℕ) := by decide +kernel
theorem pin010_cross : (64 : ℤ) * 21416611958 * 7812500000 = 10708305979 * 1000000000000 := by decide +kernel
theorem pin010_coefficient : 2 * rhoP 10 = (10708305979 / 7812500000 : ℚ) := by
  unfold rhoP
  rw [pin010_mass]
  exact doubled_eq_div 21416611958 1000000000000 7812500000 10708305979 (by decide +kernel) (by decide +kernel) pin010_cross
theorem pin010_negative : -2 * rhoP 10 = (-10708305979 / 7812500000 : ℚ) :=
  negative_doubled pin010_coefficient
theorem pin010_left_positive_shift : (1 / 4 : ℚ) + (10 : ℚ) / 32 = (9 / 16 : ℚ) :=
  (quarter_shift 10).trans (shift_eq_div 8 10 9 16 (by decide +kernel) (by decide +kernel))
theorem pin010_left_shift : -((1 / 4 : ℚ) + (10 : ℚ) / 32) = (-9 / 16 : ℚ) :=
  signed_div pin010_left_positive_shift
theorem pin010_right_positive_shift : (1 / 4 : ℚ) + (11 : ℚ) / 32 = (19 / 32 : ℚ) :=
  (quarter_shift 11).trans (shift_eq_div 8 11 19 32 (by decide +kernel) (by decide +kernel))
theorem pin010_right_shift : -((1 / 4 : ℚ) + (11 : ℚ) / 32) = (-19 / 32 : ℚ) :=
  signed_div pin010_right_positive_shift
theorem pin010_pair : ([(-2 * rhoP 10, -(1 / 4 + (10 : ℚ) / 32)), (2 * rhoP 10, -(1 / 4 + ((10 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-10708305979 / 7812500000 : ℚ), (-9 / 16 : ℚ)), ((10708305979 / 7812500000 : ℚ), (-19 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin010_negative pin010_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin010_coefficient pin010_right_shift) rfl)

theorem pin011_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 11 0 = (22357790045 : ℕ) := by decide +kernel
theorem pin011_cross : (64 : ℤ) * 22357790045 * 3125000000 = 4471558009 * 1000000000000 := by decide +kernel
theorem pin011_coefficient : 2 * rhoP 11 = (4471558009 / 3125000000 : ℚ) := by
  unfold rhoP
  rw [pin011_mass]
  exact doubled_eq_div 22357790045 1000000000000 3125000000 4471558009 (by decide +kernel) (by decide +kernel) pin011_cross
theorem pin011_negative : -2 * rhoP 11 = (-4471558009 / 3125000000 : ℚ) :=
  negative_doubled pin011_coefficient
theorem pin011_left_positive_shift : (1 / 4 : ℚ) + (11 : ℚ) / 32 = (19 / 32 : ℚ) :=
  (quarter_shift 11).trans (shift_eq_div 8 11 19 32 (by decide +kernel) (by decide +kernel))
theorem pin011_left_shift : -((1 / 4 : ℚ) + (11 : ℚ) / 32) = (-19 / 32 : ℚ) :=
  signed_div pin011_left_positive_shift
theorem pin011_right_positive_shift : (1 / 4 : ℚ) + (12 : ℚ) / 32 = (5 / 8 : ℚ) :=
  (quarter_shift 12).trans (shift_eq_div 8 12 5 8 (by decide +kernel) (by decide +kernel))
theorem pin011_right_shift : -((1 / 4 : ℚ) + (12 : ℚ) / 32) = (-5 / 8 : ℚ) :=
  signed_div pin011_right_positive_shift
theorem pin011_pair : ([(-2 * rhoP 11, -(1 / 4 + (11 : ℚ) / 32)), (2 * rhoP 11, -(1 / 4 + ((11 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-4471558009 / 3125000000 : ℚ), (-19 / 32 : ℚ)), ((4471558009 / 3125000000 : ℚ), (-5 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin011_negative pin011_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin011_coefficient pin011_right_shift) rfl)

theorem pin012_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 12 0 = (23227753576 : ℕ) := by decide +kernel
theorem pin012_cross : (64 : ℤ) * 23227753576 * 1953125000 = 2903469197 * 1000000000000 := by decide +kernel
theorem pin012_coefficient : 2 * rhoP 12 = (2903469197 / 1953125000 : ℚ) := by
  unfold rhoP
  rw [pin012_mass]
  exact doubled_eq_div 23227753576 1000000000000 1953125000 2903469197 (by decide +kernel) (by decide +kernel) pin012_cross
theorem pin012_negative : -2 * rhoP 12 = (-2903469197 / 1953125000 : ℚ) :=
  negative_doubled pin012_coefficient
theorem pin012_left_positive_shift : (1 / 4 : ℚ) + (12 : ℚ) / 32 = (5 / 8 : ℚ) :=
  (quarter_shift 12).trans (shift_eq_div 8 12 5 8 (by decide +kernel) (by decide +kernel))
theorem pin012_left_shift : -((1 / 4 : ℚ) + (12 : ℚ) / 32) = (-5 / 8 : ℚ) :=
  signed_div pin012_left_positive_shift
theorem pin012_right_positive_shift : (1 / 4 : ℚ) + (13 : ℚ) / 32 = (21 / 32 : ℚ) :=
  (quarter_shift 13).trans (shift_eq_div 8 13 21 32 (by decide +kernel) (by decide +kernel))
theorem pin012_right_shift : -((1 / 4 : ℚ) + (13 : ℚ) / 32) = (-21 / 32 : ℚ) :=
  signed_div pin012_right_positive_shift
theorem pin012_pair : ([(-2 * rhoP 12, -(1 / 4 + (12 : ℚ) / 32)), (2 * rhoP 12, -(1 / 4 + ((12 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2903469197 / 1953125000 : ℚ), (-5 / 8 : ℚ)), ((2903469197 / 1953125000 : ℚ), (-21 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin012_negative pin012_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin012_coefficient pin012_right_shift) rfl)

theorem pin013_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 13 0 = (24052577563 : ℕ) := by decide +kernel
theorem pin013_cross : (64 : ℤ) * 24052577563 * 15625000000 = 24052577563 * 1000000000000 := by decide +kernel
theorem pin013_coefficient : 2 * rhoP 13 = (24052577563 / 15625000000 : ℚ) := by
  unfold rhoP
  rw [pin013_mass]
  exact doubled_eq_div 24052577563 1000000000000 15625000000 24052577563 (by decide +kernel) (by decide +kernel) pin013_cross
theorem pin013_negative : -2 * rhoP 13 = (-24052577563 / 15625000000 : ℚ) :=
  negative_doubled pin013_coefficient
theorem pin013_left_positive_shift : (1 / 4 : ℚ) + (13 : ℚ) / 32 = (21 / 32 : ℚ) :=
  (quarter_shift 13).trans (shift_eq_div 8 13 21 32 (by decide +kernel) (by decide +kernel))
theorem pin013_left_shift : -((1 / 4 : ℚ) + (13 : ℚ) / 32) = (-21 / 32 : ℚ) :=
  signed_div pin013_left_positive_shift
theorem pin013_right_positive_shift : (1 / 4 : ℚ) + (14 : ℚ) / 32 = (11 / 16 : ℚ) :=
  (quarter_shift 14).trans (shift_eq_div 8 14 11 16 (by decide +kernel) (by decide +kernel))
theorem pin013_right_shift : -((1 / 4 : ℚ) + (14 : ℚ) / 32) = (-11 / 16 : ℚ) :=
  signed_div pin013_right_positive_shift
theorem pin013_pair : ([(-2 * rhoP 13, -(1 / 4 + (13 : ℚ) / 32)), (2 * rhoP 13, -(1 / 4 + ((13 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-24052577563 / 15625000000 : ℚ), (-21 / 32 : ℚ)), ((24052577563 / 15625000000 : ℚ), (-11 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin013_negative pin013_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin013_coefficient pin013_right_shift) rfl)

theorem pin014_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 14 0 = (24856042815 : ℕ) := by decide +kernel
theorem pin014_cross : (64 : ℤ) * 24856042815 * 3125000000 = 4971208563 * 1000000000000 := by decide +kernel
theorem pin014_coefficient : 2 * rhoP 14 = (4971208563 / 3125000000 : ℚ) := by
  unfold rhoP
  rw [pin014_mass]
  exact doubled_eq_div 24856042815 1000000000000 3125000000 4971208563 (by decide +kernel) (by decide +kernel) pin014_cross
theorem pin014_negative : -2 * rhoP 14 = (-4971208563 / 3125000000 : ℚ) :=
  negative_doubled pin014_coefficient
theorem pin014_left_positive_shift : (1 / 4 : ℚ) + (14 : ℚ) / 32 = (11 / 16 : ℚ) :=
  (quarter_shift 14).trans (shift_eq_div 8 14 11 16 (by decide +kernel) (by decide +kernel))
theorem pin014_left_shift : -((1 / 4 : ℚ) + (14 : ℚ) / 32) = (-11 / 16 : ℚ) :=
  signed_div pin014_left_positive_shift
theorem pin014_right_positive_shift : (1 / 4 : ℚ) + (15 : ℚ) / 32 = (23 / 32 : ℚ) :=
  (quarter_shift 15).trans (shift_eq_div 8 15 23 32 (by decide +kernel) (by decide +kernel))
theorem pin014_right_shift : -((1 / 4 : ℚ) + (15 : ℚ) / 32) = (-23 / 32 : ℚ) :=
  signed_div pin014_right_positive_shift
theorem pin014_pair : ([(-2 * rhoP 14, -(1 / 4 + (14 : ℚ) / 32)), (2 * rhoP 14, -(1 / 4 + ((14 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-4971208563 / 3125000000 : ℚ), (-11 / 16 : ℚ)), ((4971208563 / 3125000000 : ℚ), (-23 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin014_negative pin014_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin014_coefficient pin014_right_shift) rfl)

theorem pin015_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 15 0 = (25664897069 : ℕ) := by decide +kernel
theorem pin015_cross : (64 : ℤ) * 25664897069 * 15625000000 = 25664897069 * 1000000000000 := by decide +kernel
theorem pin015_coefficient : 2 * rhoP 15 = (25664897069 / 15625000000 : ℚ) := by
  unfold rhoP
  rw [pin015_mass]
  exact doubled_eq_div 25664897069 1000000000000 15625000000 25664897069 (by decide +kernel) (by decide +kernel) pin015_cross
theorem pin015_negative : -2 * rhoP 15 = (-25664897069 / 15625000000 : ℚ) :=
  negative_doubled pin015_coefficient
theorem pin015_left_positive_shift : (1 / 4 : ℚ) + (15 : ℚ) / 32 = (23 / 32 : ℚ) :=
  (quarter_shift 15).trans (shift_eq_div 8 15 23 32 (by decide +kernel) (by decide +kernel))
theorem pin015_left_shift : -((1 / 4 : ℚ) + (15 : ℚ) / 32) = (-23 / 32 : ℚ) :=
  signed_div pin015_left_positive_shift
theorem pin015_right_positive_shift : (1 / 4 : ℚ) + (16 : ℚ) / 32 = (3 / 4 : ℚ) :=
  (quarter_shift 16).trans (shift_eq_div 8 16 3 4 (by decide +kernel) (by decide +kernel))
theorem pin015_right_shift : -((1 / 4 : ℚ) + (16 : ℚ) / 32) = (-3 / 4 : ℚ) :=
  signed_div pin015_right_positive_shift
theorem pin015_pair : ([(-2 * rhoP 15, -(1 / 4 + (15 : ℚ) / 32)), (2 * rhoP 15, -(1 / 4 + ((15 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-25664897069 / 15625000000 : ℚ), (-23 / 32 : ℚ)), ((25664897069 / 15625000000 : ℚ), (-3 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin015_negative pin015_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin015_coefficient pin015_right_shift) rfl)

theorem pin016_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 16 0 = (26508790413 : ℕ) := by decide +kernel
theorem pin016_cross : (64 : ℤ) * 26508790413 * 15625000000 = 26508790413 * 1000000000000 := by decide +kernel
theorem pin016_coefficient : 2 * rhoP 16 = (26508790413 / 15625000000 : ℚ) := by
  unfold rhoP
  rw [pin016_mass]
  exact doubled_eq_div 26508790413 1000000000000 15625000000 26508790413 (by decide +kernel) (by decide +kernel) pin016_cross
theorem pin016_negative : -2 * rhoP 16 = (-26508790413 / 15625000000 : ℚ) :=
  negative_doubled pin016_coefficient
theorem pin016_left_positive_shift : (1 / 4 : ℚ) + (16 : ℚ) / 32 = (3 / 4 : ℚ) :=
  (quarter_shift 16).trans (shift_eq_div 8 16 3 4 (by decide +kernel) (by decide +kernel))
theorem pin016_left_shift : -((1 / 4 : ℚ) + (16 : ℚ) / 32) = (-3 / 4 : ℚ) :=
  signed_div pin016_left_positive_shift
theorem pin016_right_positive_shift : (1 / 4 : ℚ) + (17 : ℚ) / 32 = (25 / 32 : ℚ) :=
  (quarter_shift 17).trans (shift_eq_div 8 17 25 32 (by decide +kernel) (by decide +kernel))
theorem pin016_right_shift : -((1 / 4 : ℚ) + (17 : ℚ) / 32) = (-25 / 32 : ℚ) :=
  signed_div pin016_right_positive_shift
theorem pin016_pair : ([(-2 * rhoP 16, -(1 / 4 + (16 : ℚ) / 32)), (2 * rhoP 16, -(1 / 4 + ((16 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-26508790413 / 15625000000 : ℚ), (-3 / 4 : ℚ)), ((26508790413 / 15625000000 : ℚ), (-25 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin016_negative pin016_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin016_coefficient pin016_right_shift) rfl)

theorem pin017_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 17 0 = (27471321346 : ℕ) := by decide +kernel
theorem pin017_cross : (64 : ℤ) * 27471321346 * 7812500000 = 13735660673 * 1000000000000 := by decide +kernel
theorem pin017_coefficient : 2 * rhoP 17 = (13735660673 / 7812500000 : ℚ) := by
  unfold rhoP
  rw [pin017_mass]
  exact doubled_eq_div 27471321346 1000000000000 7812500000 13735660673 (by decide +kernel) (by decide +kernel) pin017_cross
theorem pin017_negative : -2 * rhoP 17 = (-13735660673 / 7812500000 : ℚ) :=
  negative_doubled pin017_coefficient
theorem pin017_left_positive_shift : (1 / 4 : ℚ) + (17 : ℚ) / 32 = (25 / 32 : ℚ) :=
  (quarter_shift 17).trans (shift_eq_div 8 17 25 32 (by decide +kernel) (by decide +kernel))
theorem pin017_left_shift : -((1 / 4 : ℚ) + (17 : ℚ) / 32) = (-25 / 32 : ℚ) :=
  signed_div pin017_left_positive_shift
theorem pin017_right_positive_shift : (1 / 4 : ℚ) + (18 : ℚ) / 32 = (13 / 16 : ℚ) :=
  (quarter_shift 18).trans (shift_eq_div 8 18 13 16 (by decide +kernel) (by decide +kernel))
theorem pin017_right_shift : -((1 / 4 : ℚ) + (18 : ℚ) / 32) = (-13 / 16 : ℚ) :=
  signed_div pin017_right_positive_shift
theorem pin017_pair : ([(-2 * rhoP 17, -(1 / 4 + (17 : ℚ) / 32)), (2 * rhoP 17, -(1 / 4 + ((17 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-13735660673 / 7812500000 : ℚ), (-25 / 32 : ℚ)), ((13735660673 / 7812500000 : ℚ), (-13 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin017_negative pin017_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin017_coefficient pin017_right_shift) rfl)

theorem pin018_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 18 0 = (28491400126 : ℕ) := by decide +kernel
theorem pin018_cross : (64 : ℤ) * 28491400126 * 7812500000 = 14245700063 * 1000000000000 := by decide +kernel
theorem pin018_coefficient : 2 * rhoP 18 = (14245700063 / 7812500000 : ℚ) := by
  unfold rhoP
  rw [pin018_mass]
  exact doubled_eq_div 28491400126 1000000000000 7812500000 14245700063 (by decide +kernel) (by decide +kernel) pin018_cross
theorem pin018_negative : -2 * rhoP 18 = (-14245700063 / 7812500000 : ℚ) :=
  negative_doubled pin018_coefficient
theorem pin018_left_positive_shift : (1 / 4 : ℚ) + (18 : ℚ) / 32 = (13 / 16 : ℚ) :=
  (quarter_shift 18).trans (shift_eq_div 8 18 13 16 (by decide +kernel) (by decide +kernel))
theorem pin018_left_shift : -((1 / 4 : ℚ) + (18 : ℚ) / 32) = (-13 / 16 : ℚ) :=
  signed_div pin018_left_positive_shift
theorem pin018_right_positive_shift : (1 / 4 : ℚ) + (19 : ℚ) / 32 = (27 / 32 : ℚ) :=
  (quarter_shift 19).trans (shift_eq_div 8 19 27 32 (by decide +kernel) (by decide +kernel))
theorem pin018_right_shift : -((1 / 4 : ℚ) + (19 : ℚ) / 32) = (-27 / 32 : ℚ) :=
  signed_div pin018_right_positive_shift
theorem pin018_pair : ([(-2 * rhoP 18, -(1 / 4 + (18 : ℚ) / 32)), (2 * rhoP 18, -(1 / 4 + ((18 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-14245700063 / 7812500000 : ℚ), (-13 / 16 : ℚ)), ((14245700063 / 7812500000 : ℚ), (-27 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin018_negative pin018_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin018_coefficient pin018_right_shift) rfl)

theorem pin019_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 19 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin019_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin019_coefficient : 2 * rhoP 19 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin019_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin019_cross
theorem pin019_negative : -2 * rhoP 19 = (-2 / 1 : ℚ) :=
  negative_doubled pin019_coefficient
theorem pin019_left_positive_shift : (1 / 4 : ℚ) + (19 : ℚ) / 32 = (27 / 32 : ℚ) :=
  (quarter_shift 19).trans (shift_eq_div 8 19 27 32 (by decide +kernel) (by decide +kernel))
theorem pin019_left_shift : -((1 / 4 : ℚ) + (19 : ℚ) / 32) = (-27 / 32 : ℚ) :=
  signed_div pin019_left_positive_shift
theorem pin019_right_positive_shift : (1 / 4 : ℚ) + (20 : ℚ) / 32 = (7 / 8 : ℚ) :=
  (quarter_shift 20).trans (shift_eq_div 8 20 7 8 (by decide +kernel) (by decide +kernel))
theorem pin019_right_shift : -((1 / 4 : ℚ) + (20 : ℚ) / 32) = (-7 / 8 : ℚ) :=
  signed_div pin019_right_positive_shift
theorem pin019_pair : ([(-2 * rhoP 19, -(1 / 4 + (19 : ℚ) / 32)), (2 * rhoP 19, -(1 / 4 + ((19 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-27 / 32 : ℚ)), ((2 / 1 : ℚ), (-7 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin019_negative pin019_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin019_coefficient pin019_right_shift) rfl)

theorem pin020_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 20 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin020_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin020_coefficient : 2 * rhoP 20 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin020_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin020_cross
theorem pin020_negative : -2 * rhoP 20 = (-2 / 1 : ℚ) :=
  negative_doubled pin020_coefficient
theorem pin020_left_positive_shift : (1 / 4 : ℚ) + (20 : ℚ) / 32 = (7 / 8 : ℚ) :=
  (quarter_shift 20).trans (shift_eq_div 8 20 7 8 (by decide +kernel) (by decide +kernel))
theorem pin020_left_shift : -((1 / 4 : ℚ) + (20 : ℚ) / 32) = (-7 / 8 : ℚ) :=
  signed_div pin020_left_positive_shift
theorem pin020_right_positive_shift : (1 / 4 : ℚ) + (21 : ℚ) / 32 = (29 / 32 : ℚ) :=
  (quarter_shift 21).trans (shift_eq_div 8 21 29 32 (by decide +kernel) (by decide +kernel))
theorem pin020_right_shift : -((1 / 4 : ℚ) + (21 : ℚ) / 32) = (-29 / 32 : ℚ) :=
  signed_div pin020_right_positive_shift
theorem pin020_pair : ([(-2 * rhoP 20, -(1 / 4 + (20 : ℚ) / 32)), (2 * rhoP 20, -(1 / 4 + ((20 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-7 / 8 : ℚ)), ((2 / 1 : ℚ), (-29 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin020_negative pin020_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin020_coefficient pin020_right_shift) rfl)

theorem pin021_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 21 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin021_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin021_coefficient : 2 * rhoP 21 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin021_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin021_cross
theorem pin021_negative : -2 * rhoP 21 = (-2 / 1 : ℚ) :=
  negative_doubled pin021_coefficient
theorem pin021_left_positive_shift : (1 / 4 : ℚ) + (21 : ℚ) / 32 = (29 / 32 : ℚ) :=
  (quarter_shift 21).trans (shift_eq_div 8 21 29 32 (by decide +kernel) (by decide +kernel))
theorem pin021_left_shift : -((1 / 4 : ℚ) + (21 : ℚ) / 32) = (-29 / 32 : ℚ) :=
  signed_div pin021_left_positive_shift
theorem pin021_right_positive_shift : (1 / 4 : ℚ) + (22 : ℚ) / 32 = (15 / 16 : ℚ) :=
  (quarter_shift 22).trans (shift_eq_div 8 22 15 16 (by decide +kernel) (by decide +kernel))
theorem pin021_right_shift : -((1 / 4 : ℚ) + (22 : ℚ) / 32) = (-15 / 16 : ℚ) :=
  signed_div pin021_right_positive_shift
theorem pin021_pair : ([(-2 * rhoP 21, -(1 / 4 + (21 : ℚ) / 32)), (2 * rhoP 21, -(1 / 4 + ((21 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-29 / 32 : ℚ)), ((2 / 1 : ℚ), (-15 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin021_negative pin021_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin021_coefficient pin021_right_shift) rfl)

theorem pin022_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 22 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin022_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin022_coefficient : 2 * rhoP 22 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin022_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin022_cross
theorem pin022_negative : -2 * rhoP 22 = (-2 / 1 : ℚ) :=
  negative_doubled pin022_coefficient
theorem pin022_left_positive_shift : (1 / 4 : ℚ) + (22 : ℚ) / 32 = (15 / 16 : ℚ) :=
  (quarter_shift 22).trans (shift_eq_div 8 22 15 16 (by decide +kernel) (by decide +kernel))
theorem pin022_left_shift : -((1 / 4 : ℚ) + (22 : ℚ) / 32) = (-15 / 16 : ℚ) :=
  signed_div pin022_left_positive_shift
theorem pin022_right_positive_shift : (1 / 4 : ℚ) + (23 : ℚ) / 32 = (31 / 32 : ℚ) :=
  (quarter_shift 23).trans (shift_eq_div 8 23 31 32 (by decide +kernel) (by decide +kernel))
theorem pin022_right_shift : -((1 / 4 : ℚ) + (23 : ℚ) / 32) = (-31 / 32 : ℚ) :=
  signed_div pin022_right_positive_shift
theorem pin022_pair : ([(-2 * rhoP 22, -(1 / 4 + (22 : ℚ) / 32)), (2 * rhoP 22, -(1 / 4 + ((22 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-15 / 16 : ℚ)), ((2 / 1 : ℚ), (-31 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin022_negative pin022_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin022_coefficient pin022_right_shift) rfl)

theorem pin023_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 23 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin023_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin023_coefficient : 2 * rhoP 23 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin023_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin023_cross
theorem pin023_negative : -2 * rhoP 23 = (-2 / 1 : ℚ) :=
  negative_doubled pin023_coefficient
theorem pin023_left_positive_shift : (1 / 4 : ℚ) + (23 : ℚ) / 32 = (31 / 32 : ℚ) :=
  (quarter_shift 23).trans (shift_eq_div 8 23 31 32 (by decide +kernel) (by decide +kernel))
theorem pin023_left_shift : -((1 / 4 : ℚ) + (23 : ℚ) / 32) = (-31 / 32 : ℚ) :=
  signed_div pin023_left_positive_shift
theorem pin023_right_positive_shift : (1 / 4 : ℚ) + (24 : ℚ) / 32 = (1 / 1 : ℚ) :=
  (quarter_shift 24).trans (shift_eq_div 8 24 1 1 (by decide +kernel) (by decide +kernel))
theorem pin023_right_shift : -((1 / 4 : ℚ) + (24 : ℚ) / 32) = (-1 / 1 : ℚ) :=
  signed_div pin023_right_positive_shift
theorem pin023_pair : ([(-2 * rhoP 23, -(1 / 4 + (23 : ℚ) / 32)), (2 * rhoP 23, -(1 / 4 + ((23 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-31 / 32 : ℚ)), ((2 / 1 : ℚ), (-1 / 1 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin023_negative pin023_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin023_coefficient pin023_right_shift) rfl)

theorem pin024_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 24 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin024_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin024_coefficient : 2 * rhoP 24 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin024_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin024_cross
theorem pin024_negative : -2 * rhoP 24 = (-2 / 1 : ℚ) :=
  negative_doubled pin024_coefficient
theorem pin024_left_positive_shift : (1 / 4 : ℚ) + (24 : ℚ) / 32 = (1 / 1 : ℚ) :=
  (quarter_shift 24).trans (shift_eq_div 8 24 1 1 (by decide +kernel) (by decide +kernel))
theorem pin024_left_shift : -((1 / 4 : ℚ) + (24 : ℚ) / 32) = (-1 / 1 : ℚ) :=
  signed_div pin024_left_positive_shift
theorem pin024_right_positive_shift : (1 / 4 : ℚ) + (25 : ℚ) / 32 = (33 / 32 : ℚ) :=
  (quarter_shift 25).trans (shift_eq_div 8 25 33 32 (by decide +kernel) (by decide +kernel))
theorem pin024_right_shift : -((1 / 4 : ℚ) + (25 : ℚ) / 32) = (-33 / 32 : ℚ) :=
  signed_div pin024_right_positive_shift
theorem pin024_pair : ([(-2 * rhoP 24, -(1 / 4 + (24 : ℚ) / 32)), (2 * rhoP 24, -(1 / 4 + ((24 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-1 / 1 : ℚ)), ((2 / 1 : ℚ), (-33 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin024_negative pin024_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin024_coefficient pin024_right_shift) rfl)

theorem pin025_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 25 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin025_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin025_coefficient : 2 * rhoP 25 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin025_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin025_cross
theorem pin025_negative : -2 * rhoP 25 = (-2 / 1 : ℚ) :=
  negative_doubled pin025_coefficient
theorem pin025_left_positive_shift : (1 / 4 : ℚ) + (25 : ℚ) / 32 = (33 / 32 : ℚ) :=
  (quarter_shift 25).trans (shift_eq_div 8 25 33 32 (by decide +kernel) (by decide +kernel))
theorem pin025_left_shift : -((1 / 4 : ℚ) + (25 : ℚ) / 32) = (-33 / 32 : ℚ) :=
  signed_div pin025_left_positive_shift
theorem pin025_right_positive_shift : (1 / 4 : ℚ) + (26 : ℚ) / 32 = (17 / 16 : ℚ) :=
  (quarter_shift 26).trans (shift_eq_div 8 26 17 16 (by decide +kernel) (by decide +kernel))
theorem pin025_right_shift : -((1 / 4 : ℚ) + (26 : ℚ) / 32) = (-17 / 16 : ℚ) :=
  signed_div pin025_right_positive_shift
theorem pin025_pair : ([(-2 * rhoP 25, -(1 / 4 + (25 : ℚ) / 32)), (2 * rhoP 25, -(1 / 4 + ((25 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-33 / 32 : ℚ)), ((2 / 1 : ℚ), (-17 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin025_negative pin025_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin025_coefficient pin025_right_shift) rfl)

theorem pin026_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 26 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin026_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin026_coefficient : 2 * rhoP 26 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin026_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin026_cross
theorem pin026_negative : -2 * rhoP 26 = (-2 / 1 : ℚ) :=
  negative_doubled pin026_coefficient
theorem pin026_left_positive_shift : (1 / 4 : ℚ) + (26 : ℚ) / 32 = (17 / 16 : ℚ) :=
  (quarter_shift 26).trans (shift_eq_div 8 26 17 16 (by decide +kernel) (by decide +kernel))
theorem pin026_left_shift : -((1 / 4 : ℚ) + (26 : ℚ) / 32) = (-17 / 16 : ℚ) :=
  signed_div pin026_left_positive_shift
theorem pin026_right_positive_shift : (1 / 4 : ℚ) + (27 : ℚ) / 32 = (35 / 32 : ℚ) :=
  (quarter_shift 27).trans (shift_eq_div 8 27 35 32 (by decide +kernel) (by decide +kernel))
theorem pin026_right_shift : -((1 / 4 : ℚ) + (27 : ℚ) / 32) = (-35 / 32 : ℚ) :=
  signed_div pin026_right_positive_shift
theorem pin026_pair : ([(-2 * rhoP 26, -(1 / 4 + (26 : ℚ) / 32)), (2 * rhoP 26, -(1 / 4 + ((26 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-17 / 16 : ℚ)), ((2 / 1 : ℚ), (-35 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin026_negative pin026_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin026_coefficient pin026_right_shift) rfl)

theorem pin027_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 27 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin027_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin027_coefficient : 2 * rhoP 27 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin027_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin027_cross
theorem pin027_negative : -2 * rhoP 27 = (-2 / 1 : ℚ) :=
  negative_doubled pin027_coefficient
theorem pin027_left_positive_shift : (1 / 4 : ℚ) + (27 : ℚ) / 32 = (35 / 32 : ℚ) :=
  (quarter_shift 27).trans (shift_eq_div 8 27 35 32 (by decide +kernel) (by decide +kernel))
theorem pin027_left_shift : -((1 / 4 : ℚ) + (27 : ℚ) / 32) = (-35 / 32 : ℚ) :=
  signed_div pin027_left_positive_shift
theorem pin027_right_positive_shift : (1 / 4 : ℚ) + (28 : ℚ) / 32 = (9 / 8 : ℚ) :=
  (quarter_shift 28).trans (shift_eq_div 8 28 9 8 (by decide +kernel) (by decide +kernel))
theorem pin027_right_shift : -((1 / 4 : ℚ) + (28 : ℚ) / 32) = (-9 / 8 : ℚ) :=
  signed_div pin027_right_positive_shift
theorem pin027_pair : ([(-2 * rhoP 27, -(1 / 4 + (27 : ℚ) / 32)), (2 * rhoP 27, -(1 / 4 + ((27 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-35 / 32 : ℚ)), ((2 / 1 : ℚ), (-9 / 8 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin027_negative pin027_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin027_coefficient pin027_right_shift) rfl)

theorem pin028_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 28 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin028_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin028_coefficient : 2 * rhoP 28 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin028_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin028_cross
theorem pin028_negative : -2 * rhoP 28 = (-2 / 1 : ℚ) :=
  negative_doubled pin028_coefficient
theorem pin028_left_positive_shift : (1 / 4 : ℚ) + (28 : ℚ) / 32 = (9 / 8 : ℚ) :=
  (quarter_shift 28).trans (shift_eq_div 8 28 9 8 (by decide +kernel) (by decide +kernel))
theorem pin028_left_shift : -((1 / 4 : ℚ) + (28 : ℚ) / 32) = (-9 / 8 : ℚ) :=
  signed_div pin028_left_positive_shift
theorem pin028_right_positive_shift : (1 / 4 : ℚ) + (29 : ℚ) / 32 = (37 / 32 : ℚ) :=
  (quarter_shift 29).trans (shift_eq_div 8 29 37 32 (by decide +kernel) (by decide +kernel))
theorem pin028_right_shift : -((1 / 4 : ℚ) + (29 : ℚ) / 32) = (-37 / 32 : ℚ) :=
  signed_div pin028_right_positive_shift
theorem pin028_pair : ([(-2 * rhoP 28, -(1 / 4 + (28 : ℚ) / 32)), (2 * rhoP 28, -(1 / 4 + ((28 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-9 / 8 : ℚ)), ((2 / 1 : ℚ), (-37 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin028_negative pin028_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin028_coefficient pin028_right_shift) rfl)

theorem pin029_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 29 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin029_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin029_coefficient : 2 * rhoP 29 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin029_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin029_cross
theorem pin029_negative : -2 * rhoP 29 = (-2 / 1 : ℚ) :=
  negative_doubled pin029_coefficient
theorem pin029_left_positive_shift : (1 / 4 : ℚ) + (29 : ℚ) / 32 = (37 / 32 : ℚ) :=
  (quarter_shift 29).trans (shift_eq_div 8 29 37 32 (by decide +kernel) (by decide +kernel))
theorem pin029_left_shift : -((1 / 4 : ℚ) + (29 : ℚ) / 32) = (-37 / 32 : ℚ) :=
  signed_div pin029_left_positive_shift
theorem pin029_right_positive_shift : (1 / 4 : ℚ) + (30 : ℚ) / 32 = (19 / 16 : ℚ) :=
  (quarter_shift 30).trans (shift_eq_div 8 30 19 16 (by decide +kernel) (by decide +kernel))
theorem pin029_right_shift : -((1 / 4 : ℚ) + (30 : ℚ) / 32) = (-19 / 16 : ℚ) :=
  signed_div pin029_right_positive_shift
theorem pin029_pair : ([(-2 * rhoP 29, -(1 / 4 + (29 : ℚ) / 32)), (2 * rhoP 29, -(1 / 4 + ((29 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-37 / 32 : ℚ)), ((2 / 1 : ℚ), (-19 / 16 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin029_negative pin029_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin029_coefficient pin029_right_shift) rfl)

theorem pin030_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 30 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin030_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin030_coefficient : 2 * rhoP 30 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin030_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin030_cross
theorem pin030_negative : -2 * rhoP 30 = (-2 / 1 : ℚ) :=
  negative_doubled pin030_coefficient
theorem pin030_left_positive_shift : (1 / 4 : ℚ) + (30 : ℚ) / 32 = (19 / 16 : ℚ) :=
  (quarter_shift 30).trans (shift_eq_div 8 30 19 16 (by decide +kernel) (by decide +kernel))
theorem pin030_left_shift : -((1 / 4 : ℚ) + (30 : ℚ) / 32) = (-19 / 16 : ℚ) :=
  signed_div pin030_left_positive_shift
theorem pin030_right_positive_shift : (1 / 4 : ℚ) + (31 : ℚ) / 32 = (39 / 32 : ℚ) :=
  (quarter_shift 31).trans (shift_eq_div 8 31 39 32 (by decide +kernel) (by decide +kernel))
theorem pin030_right_shift : -((1 / 4 : ℚ) + (31 : ℚ) / 32) = (-39 / 32 : ℚ) :=
  signed_div pin030_right_positive_shift
theorem pin030_pair : ([(-2 * rhoP 30, -(1 / 4 + (30 : ℚ) / 32)), (2 * rhoP 30, -(1 / 4 + ((30 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-19 / 16 : ℚ)), ((2 / 1 : ℚ), (-39 / 32 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin030_negative pin030_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin030_coefficient pin030_right_shift) rfl)

theorem pin031_mass : Li2Lean.P0.ConfigData.pinnedMassUnits.getD 31 0 = (31250000000 : ℕ) := by decide +kernel
theorem pin031_cross : (64 : ℤ) * 31250000000 * 1 = 2 * 1000000000000 := by decide +kernel
theorem pin031_coefficient : 2 * rhoP 31 = (2 / 1 : ℚ) := by
  unfold rhoP
  rw [pin031_mass]
  exact doubled_eq_div 31250000000 1000000000000 1 2 (by decide +kernel) (by decide +kernel) pin031_cross
theorem pin031_negative : -2 * rhoP 31 = (-2 / 1 : ℚ) :=
  negative_doubled pin031_coefficient
theorem pin031_left_positive_shift : (1 / 4 : ℚ) + (31 : ℚ) / 32 = (39 / 32 : ℚ) :=
  (quarter_shift 31).trans (shift_eq_div 8 31 39 32 (by decide +kernel) (by decide +kernel))
theorem pin031_left_shift : -((1 / 4 : ℚ) + (31 : ℚ) / 32) = (-39 / 32 : ℚ) :=
  signed_div pin031_left_positive_shift
theorem pin031_right_positive_shift : (1 / 4 : ℚ) + (32 : ℚ) / 32 = (5 / 4 : ℚ) :=
  (quarter_shift 32).trans (shift_eq_div 8 32 5 4 (by decide +kernel) (by decide +kernel))
theorem pin031_right_shift : -((1 / 4 : ℚ) + (32 : ℚ) / 32) = (-5 / 4 : ℚ) :=
  signed_div pin031_right_positive_shift
theorem pin031_pair : ([(-2 * rhoP 31, -(1 / 4 + (31 : ℚ) / 32)), (2 * rhoP 31, -(1 / 4 + ((31 + 1 : ℕ) : ℚ) / 32))] : List (ℚ × ℚ)) = [((-2 / 1 : ℚ), (-39 / 32 : ℚ)), ((2 / 1 : ℚ), (-5 / 4 : ℚ))] := by
  exact congrArg₂ List.cons (congrArg₂ Prod.mk pin031_negative pin031_left_shift)
    (congrArg₂ List.cons (congrArg₂ Prod.mk pin031_coefficient pin031_right_shift) rfl)

end Li2Lean.P0.CA.Pinned.Root127CrossMultiplyRollout

end
