/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G005.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G005082X : Rat := ((12031084632916449529081 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082Y : Rat := ((79949022730000000 : Rat) / 1001218864292344169)
def q11EdgeS001G005082Xp : Rat := ((-89256625114200000 : Rat) / 1001218864292344169)
def q11EdgeS001G005082Yp : Rat := ((228720880077053185299 : Rat) / 200243772858468833800)
theorem q11EdgeS001G005082X_exact : ellXq q11LiteralS001G005082C = q11EdgeS001G005082X := by
  have hBridge1 : q11LiteralS001G005082C = N3.frac (998781135707655831) (1001218864292344169) := by simp only [q11LiteralS001G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10012188642923441690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (998781135707655831 : Int) * (10012188642923441690000 : Int) = (12767419257750964487673 : Int) * 10000 * 1001218864292344169 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G005082C) = N3.frac (12767419257750964487673) (10012188642923441690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10012188642923441690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5006094321461720845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10012188642923441690000 + (12767419257750964487673 : Int) * 10000) * (5006094321461720845000 : Int) = (12031084632916449529081 : Int) * 10000 * 10012188642923441690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G005082C)) = N3.frac (12031084632916449529081) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G005082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G005082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G005082C = N3.frac (12031084632916449529081) (5006094321461720845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := by simp only [q11EdgeS001G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5006094321461720845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5006094321461720845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12031084632916449529081 : Int) * 5006094321461720845000 = (12031084632916449529081 : Int) * 5006094321461720845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G005082C = q11EdgeS001G005082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G005082Y_exact : ellYq q11LiteralS001G005082S = q11EdgeS001G005082Y := by
  have hBridge1 : q11LiteralS001G005082S = N3.frac (69824474000000000) (1001218864292344169) := by simp only [q11LiteralS001G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (69824474000000000 : Int) * (1001218864292344169 : Int) = (79949022730000000 : Int) * 200 * 1001218864292344169 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G005082S) = N3.frac (79949022730000000) (1001218864292344169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G005082S = (((229 : Rat) / 200) * q11LiteralS001G005082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G005082S = N3.frac (79949022730000000) (1001218864292344169) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := by simp only [q11EdgeS001G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (79949022730000000 : Int) * 1001218864292344169 = (79949022730000000 : Int) * 1001218864292344169 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G005082S = q11EdgeS001G005082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G005082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G005082S = q11EdgeS001G005082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G005082S = N3.frac (69824474000000000) (1001218864292344169) := by simp only [q11LiteralS001G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (69824474000000000 : Int) * (1001218864292344169 : Int) = (-89256625114200000 : Int) * 10000 * 1001218864292344169 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G005082S) = N3.frac (-89256625114200000) (1001218864292344169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G005082Xp = N3.frac (-89256625114200000) (1001218864292344169) := by simp only [q11EdgeS001G005082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-89256625114200000 : Int) * 1001218864292344169 = (-89256625114200000 : Int) * 1001218864292344169 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G005082S) = q11EdgeS001G005082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G005082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G005082C = q11EdgeS001G005082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G005082C = N3.frac (998781135707655831) (1001218864292344169) := by simp only [q11LiteralS001G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200243772858468833800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (998781135707655831 : Int) * (200243772858468833800 : Int) = (228720880077053185299 : Int) * 200 * 1001218864292344169 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G005082C) = N3.frac (228720880077053185299) (200243772858468833800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082Yp = N3.frac (228720880077053185299) (200243772858468833800) := by simp only [q11EdgeS001G005082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200243772858468833800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200243772858468833800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228720880077053185299 : Int) * 200243772858468833800 = (228720880077053185299 : Int) * 200243772858468833800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G005082C) = q11EdgeS001G005082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
