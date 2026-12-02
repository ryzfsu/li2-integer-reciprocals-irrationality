/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G017.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G017082X : Rat := ((12019693141348611356609 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082Y : Rat := ((293149474590000000 : Rat) / 1016387295141662641)
def q11EdgeS003G017082Xp : Rat := ((-327277705998600000 : Rat) / 1016387295141662641)
def q11EdgeS003G017082Yp : Rat := ((225247309412559255211 : Rat) / 203277459028332528200)
theorem q11EdgeS003G017082X_exact : ellXq q11LiteralS003G017082C = q11EdgeS003G017082X := by
  have hBridge1 : q11LiteralS003G017082C = N3.frac (983612704858337359) (1016387295141662641) := by simp only [q11LiteralS003G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10163872951416626410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (983612704858337359 : Int) * (10163872951416626410000 : Int) = (12573521206204126460097 : Int) * 10000 * 1016387295141662641 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G017082C) = N3.frac (12573521206204126460097) (10163872951416626410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10163872951416626410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5081936475708313205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10163872951416626410000 + (12573521206204126460097 : Int) * 10000) * (5081936475708313205000 : Int) = (12019693141348611356609 : Int) * 10000 * 10163872951416626410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G017082C)) = N3.frac (12019693141348611356609) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G017082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G017082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G017082C = N3.frac (12019693141348611356609) (5081936475708313205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := by simp only [q11EdgeS003G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5081936475708313205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5081936475708313205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12019693141348611356609 : Int) * 5081936475708313205000 = (12019693141348611356609 : Int) * 5081936475708313205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G017082C = q11EdgeS003G017082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G017082Y_exact : ellYq q11LiteralS003G017082S = q11EdgeS003G017082Y := by
  have hBridge1 : q11LiteralS003G017082S = N3.frac (256025742000000000) (1016387295141662641) := by simp only [q11LiteralS003G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (256025742000000000 : Int) * (1016387295141662641 : Int) = (293149474590000000 : Int) * 200 * 1016387295141662641 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G017082S) = N3.frac (293149474590000000) (1016387295141662641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G017082S = (((229 : Rat) / 200) * q11LiteralS003G017082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G017082S = N3.frac (293149474590000000) (1016387295141662641) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := by simp only [q11EdgeS003G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (293149474590000000 : Int) * 1016387295141662641 = (293149474590000000 : Int) * 1016387295141662641 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G017082S = q11EdgeS003G017082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G017082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G017082S = q11EdgeS003G017082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G017082S = N3.frac (256025742000000000) (1016387295141662641) := by simp only [q11LiteralS003G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (256025742000000000 : Int) * (1016387295141662641 : Int) = (-327277705998600000 : Int) * 10000 * 1016387295141662641 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G017082S) = N3.frac (-327277705998600000) (1016387295141662641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G017082Xp = N3.frac (-327277705998600000) (1016387295141662641) := by simp only [q11EdgeS003G017082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-327277705998600000 : Int) * 1016387295141662641 = (-327277705998600000 : Int) * 1016387295141662641 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G017082S) = q11EdgeS003G017082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G017082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G017082C = q11EdgeS003G017082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G017082C = N3.frac (983612704858337359) (1016387295141662641) := by simp only [q11LiteralS003G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (203277459028332528200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (983612704858337359 : Int) * (203277459028332528200 : Int) = (225247309412559255211 : Int) * 200 * 1016387295141662641 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G017082C) = N3.frac (225247309412559255211) (203277459028332528200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082Yp = N3.frac (225247309412559255211) (203277459028332528200) := by simp only [q11EdgeS003G017082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (203277459028332528200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (203277459028332528200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (225247309412559255211 : Int) * 203277459028332528200 = (225247309412559255211 : Int) * 203277459028332528200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G017082C) = q11EdgeS003G017082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
