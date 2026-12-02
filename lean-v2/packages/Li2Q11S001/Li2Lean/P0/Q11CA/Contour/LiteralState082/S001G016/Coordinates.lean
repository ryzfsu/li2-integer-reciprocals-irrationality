/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G016.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G016082X : Rat := ((187977936182507134081 : Rat) / 78271896254945845000)
def q11EdgeS001G016082Y : Rat := ((1551550283750000 : Rat) / 15654379250989169)
def q11EdgeS001G016082Xp : Rat := ((-1732180548225000 : Rat) / 15654379250989169)
def q11EdgeS001G016082Yp : Rat := ((3571397151523480299 : Rat) / 3130875850197833800)
theorem q11EdgeS001G016082X_exact : ellXq q11LiteralS001G016082C = q11EdgeS001G016082X := by
  have hBridge1 : q11LiteralS001G016082C = N3.frac (15595620749010831) (15654379250989169) := by simp only [q11LiteralS001G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (156543792509891690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (15595620749010831 : Int) * (156543792509891690000 : Int) = (199358820034605452673 : Int) * 10000 * 15654379250989169 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G016082C) = N3.frac (199358820034605452673) (156543792509891690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (156543792509891690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78271896254945845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 156543792509891690000 + (199358820034605452673 : Int) * 10000) * (78271896254945845000 : Int) = (187977936182507134081 : Int) * 10000 * 156543792509891690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G016082C)) = N3.frac (187977936182507134081) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G016082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G016082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G016082C = N3.frac (187977936182507134081) (78271896254945845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := by simp only [q11EdgeS001G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (78271896254945845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78271896254945845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187977936182507134081 : Int) * 78271896254945845000 = (187977936182507134081 : Int) * 78271896254945845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G016082C = q11EdgeS001G016082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G016082Y_exact : ellYq q11LiteralS001G016082S = q11EdgeS001G016082Y := by
  have hBridge1 : q11LiteralS001G016082S = N3.frac (1355065750000000) (15654379250989169) := by simp only [q11LiteralS001G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1355065750000000 : Int) * (15654379250989169 : Int) = (1551550283750000 : Int) * 200 * 15654379250989169 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G016082S) = N3.frac (1551550283750000) (15654379250989169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G016082S = (((229 : Rat) / 200) * q11LiteralS001G016082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G016082S = N3.frac (1551550283750000) (15654379250989169) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := by simp only [q11EdgeS001G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1551550283750000 : Int) * 15654379250989169 = (1551550283750000 : Int) * 15654379250989169 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G016082S = q11EdgeS001G016082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G016082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G016082S = q11EdgeS001G016082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G016082S = N3.frac (1355065750000000) (15654379250989169) := by simp only [q11LiteralS001G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1355065750000000 : Int) * (15654379250989169 : Int) = (-1732180548225000 : Int) * 10000 * 15654379250989169 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G016082S) = N3.frac (-1732180548225000) (15654379250989169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G016082Xp = N3.frac (-1732180548225000) (15654379250989169) := by simp only [q11EdgeS001G016082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1732180548225000 : Int) * 15654379250989169 = (-1732180548225000 : Int) * 15654379250989169 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G016082S) = q11EdgeS001G016082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G016082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G016082C = q11EdgeS001G016082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G016082C = N3.frac (15595620749010831) (15654379250989169) := by simp only [q11LiteralS001G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15654379250989169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3130875850197833800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (15595620749010831 : Int) * (3130875850197833800 : Int) = (3571397151523480299 : Int) * 200 * 15654379250989169 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G016082C) = N3.frac (3571397151523480299) (3130875850197833800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082Yp = N3.frac (3571397151523480299) (3130875850197833800) := by simp only [q11EdgeS001G016082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3130875850197833800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3130875850197833800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3571397151523480299 : Int) * 3130875850197833800 = (3571397151523480299 : Int) * 3130875850197833800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G016082C) = q11EdgeS001G016082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
