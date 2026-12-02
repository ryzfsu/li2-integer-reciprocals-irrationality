/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G024.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G024082X : Rat := ((3007539755911613960929 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082Y : Rat := ((28345206655000000 : Rat) / 250612841662298321)
def q11EdgeS001G024082Xp : Rat := ((-31645133333700000 : Rat) / 250612841662298321)
def q11EdgeS001G024082Yp : Rat := ((57109659259333684491 : Rat) / 50122568332459664200)
theorem q11EdgeS001G024082X_exact : ellXq q11LiteralS001G024082C = q11EdgeS001G024082X := by
  have hBridge1 : q11LiteralS001G024082C = N3.frac (249387158337701679) (250612841662298321) := by simp only [q11LiteralS001G024082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2506128416622983210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249387158337701679 : Int) * (2506128416622983210000 : Int) = (3187916045030840562657 : Int) * 10000 * 250612841662298321 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G024082C) = N3.frac (3187916045030840562657) (2506128416622983210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2506128416622983210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1253064208311491605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2506128416622983210000 + (3187916045030840562657 : Int) * 10000) * (1253064208311491605000 : Int) = (3007539755911613960929 : Int) * 10000 * 2506128416622983210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G024082C)) = N3.frac (3007539755911613960929) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G024082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G024082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G024082C = N3.frac (3007539755911613960929) (1253064208311491605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := by simp only [q11EdgeS001G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1253064208311491605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1253064208311491605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007539755911613960929 : Int) * 1253064208311491605000 = (3007539755911613960929 : Int) * 1253064208311491605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G024082C = q11EdgeS001G024082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G024082Y_exact : ellYq q11LiteralS001G024082S = q11EdgeS001G024082Y := by
  have hBridge1 : q11LiteralS001G024082S = N3.frac (24755639000000000) (250612841662298321) := by simp only [q11LiteralS001G024082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (24755639000000000 : Int) * (250612841662298321 : Int) = (28345206655000000 : Int) * 200 * 250612841662298321 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G024082S) = N3.frac (28345206655000000) (250612841662298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G024082S = (((229 : Rat) / 200) * q11LiteralS001G024082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G024082S = N3.frac (28345206655000000) (250612841662298321) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := by simp only [q11EdgeS001G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28345206655000000 : Int) * 250612841662298321 = (28345206655000000 : Int) * 250612841662298321 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G024082S = q11EdgeS001G024082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G024082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G024082S = q11EdgeS001G024082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G024082S = N3.frac (24755639000000000) (250612841662298321) := by simp only [q11LiteralS001G024082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (24755639000000000 : Int) * (250612841662298321 : Int) = (-31645133333700000 : Int) * 10000 * 250612841662298321 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G024082S) = N3.frac (-31645133333700000) (250612841662298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G024082Xp = N3.frac (-31645133333700000) (250612841662298321) := by simp only [q11EdgeS001G024082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-31645133333700000 : Int) * 250612841662298321 = (-31645133333700000 : Int) * 250612841662298321 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G024082S) = q11EdgeS001G024082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G024082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G024082C = q11EdgeS001G024082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G024082C = N3.frac (249387158337701679) (250612841662298321) := by simp only [q11LiteralS001G024082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250612841662298321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50122568332459664200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249387158337701679 : Int) * (50122568332459664200 : Int) = (57109659259333684491 : Int) * 200 * 250612841662298321 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G024082C) = N3.frac (57109659259333684491) (50122568332459664200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082Yp = N3.frac (57109659259333684491) (50122568332459664200) := by simp only [q11EdgeS001G024082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50122568332459664200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50122568332459664200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57109659259333684491 : Int) * 50122568332459664200 = (57109659259333684491 : Int) * 50122568332459664200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G024082C) = q11EdgeS001G024082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
