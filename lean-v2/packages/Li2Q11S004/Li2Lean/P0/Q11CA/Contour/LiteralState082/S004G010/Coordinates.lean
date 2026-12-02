/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G010.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G010082X : Rat := ((186797065192630280729 : Rat) / 86133886866642605000)
def q11EdgeS004G010082Y : Rat := ((11456357898750000 : Rat) / 17226777373328521)
def q11EdgeS004G010082Xp : Rat := ((-12790098080325000 : Rat) / 17226777373328521)
def q11EdgeS004G010082Yp : Rat := ((3211317981507768691 : Rat) / 3445355474665704200)
theorem q11EdgeS004G010082X_exact : ellXq q11LiteralS004G010082C = q11EdgeS004G010082X := by
  have hBridge1 : q11LiteralS004G010082C = N3.frac (14023222626671479) (17226777373328521) := by simp only [q11LiteralS004G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (172267773733285210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (14023222626671479 : Int) * (172267773733285210000 : Int) = (179258854836741516057 : Int) * 10000 * 17226777373328521 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G010082C) = N3.frac (179258854836741516057) (172267773733285210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (172267773733285210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (86133886866642605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 172267773733285210000 + (179258854836741516057 : Int) * 10000) * (86133886866642605000 : Int) = (186797065192630280729 : Int) * 10000 * 172267773733285210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G010082C)) = N3.frac (186797065192630280729) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G010082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G010082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G010082C = N3.frac (186797065192630280729) (86133886866642605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := by simp only [q11EdgeS004G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (86133886866642605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (86133886866642605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (186797065192630280729 : Int) * 86133886866642605000 = (186797065192630280729 : Int) * 86133886866642605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G010082C = q11EdgeS004G010082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G010082Y_exact : ellYq q11LiteralS004G010082S = q11EdgeS004G010082Y := by
  have hBridge1 : q11LiteralS004G010082S = N3.frac (10005552750000000) (17226777373328521) := by simp only [q11LiteralS004G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (10005552750000000 : Int) * (17226777373328521 : Int) = (11456357898750000 : Int) * 200 * 17226777373328521 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G010082S) = N3.frac (11456357898750000) (17226777373328521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G010082S = (((229 : Rat) / 200) * q11LiteralS004G010082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G010082S = N3.frac (11456357898750000) (17226777373328521) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := by simp only [q11EdgeS004G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11456357898750000 : Int) * 17226777373328521 = (11456357898750000 : Int) * 17226777373328521 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G010082S = q11EdgeS004G010082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G010082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G010082S = q11EdgeS004G010082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G010082S = N3.frac (10005552750000000) (17226777373328521) := by simp only [q11LiteralS004G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (10005552750000000 : Int) * (17226777373328521 : Int) = (-12790098080325000 : Int) * 10000 * 17226777373328521 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G010082S) = N3.frac (-12790098080325000) (17226777373328521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G010082Xp = N3.frac (-12790098080325000) (17226777373328521) := by simp only [q11EdgeS004G010082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12790098080325000 : Int) * 17226777373328521 = (-12790098080325000 : Int) * 17226777373328521 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G010082S) = q11EdgeS004G010082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G010082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G010082C = q11EdgeS004G010082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G010082C = N3.frac (14023222626671479) (17226777373328521) := by simp only [q11LiteralS004G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17226777373328521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3445355474665704200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (14023222626671479 : Int) * (3445355474665704200 : Int) = (3211317981507768691 : Int) * 200 * 17226777373328521 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G010082C) = N3.frac (3211317981507768691) (3445355474665704200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082Yp = N3.frac (3211317981507768691) (3445355474665704200) := by simp only [q11EdgeS004G010082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3445355474665704200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3445355474665704200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3211317981507768691 : Int) * 3445355474665704200 = (3211317981507768691 : Int) * 3445355474665704200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G010082C) = q11EdgeS004G010082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
