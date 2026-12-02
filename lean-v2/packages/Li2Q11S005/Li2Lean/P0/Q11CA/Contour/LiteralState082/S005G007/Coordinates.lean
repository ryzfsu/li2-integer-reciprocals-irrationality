/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G007082X : Rat := ((4526791192511800441 : Rat) / 3904186467964045000)
def q11EdgeS005G007082Y : Rat := ((893789427400000 : Rat) / 780837293592809)
def q11EdgeS005G007082Xp : Rat := ((-997843689996000 : Rat) / 780837293592809)
def q11EdgeS005G007082Yp : Rat := ((4388259767246739 : Rat) / 156167458718561800)
theorem q11EdgeS005G007082X_exact : ellXq q11LiteralS005G007082C = q11EdgeS005G007082X := by
  have hBridge1 : q11LiteralS005G007082C = N3.frac (19162706407191) (780837293592809) := by simp only [q11LiteralS005G007082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (7808372935928090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (19162706407191 : Int) * (7808372935928090000 : Int) = (244956876003122553 : Int) * 10000 * 780837293592809 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G007082C) = N3.frac (244956876003122553) (7808372935928090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7808372935928090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 7808372935928090000 + (244956876003122553 : Int) * 10000) * (3904186467964045000 : Int) = (4526791192511800441 : Int) * 10000 * 7808372935928090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G007082C)) = N3.frac (4526791192511800441) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G007082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G007082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G007082C = N3.frac (4526791192511800441) (3904186467964045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4526791192511800441 : Int) * 3904186467964045000 = (4526791192511800441 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G007082C = q11EdgeS005G007082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G007082Y_exact : ellYq q11LiteralS005G007082S = q11EdgeS005G007082Y := by
  have hBridge1 : q11LiteralS005G007082S = N3.frac (780602120000000) (780837293592809) := by simp only [q11LiteralS005G007082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (780602120000000 : Int) * (780837293592809 : Int) = (893789427400000 : Int) * 200 * 780837293592809 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G007082S) = N3.frac (893789427400000) (780837293592809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G007082S = (((229 : Rat) / 200) * q11LiteralS005G007082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G007082S = N3.frac (893789427400000) (780837293592809) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (893789427400000 : Int) * 780837293592809 = (893789427400000 : Int) * 780837293592809 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G007082S = q11EdgeS005G007082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G007082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G007082S = q11EdgeS005G007082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G007082S = N3.frac (780602120000000) (780837293592809) := by simp only [q11LiteralS005G007082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (780602120000000 : Int) * (780837293592809 : Int) = (-997843689996000 : Int) * 10000 * 780837293592809 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G007082S) = N3.frac (-997843689996000) (780837293592809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G007082Xp = N3.frac (-997843689996000) (780837293592809) := by simp only [q11EdgeS005G007082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-997843689996000 : Int) * 780837293592809 = (-997843689996000 : Int) * 780837293592809 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G007082S) = q11EdgeS005G007082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G007082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G007082C = q11EdgeS005G007082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G007082C = N3.frac (19162706407191) (780837293592809) := by simp only [q11LiteralS005G007082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (19162706407191 : Int) * (156167458718561800 : Int) = (4388259767246739 : Int) * 200 * 780837293592809 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G007082C) = N3.frac (4388259767246739) (156167458718561800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082Yp = N3.frac (4388259767246739) (156167458718561800) := by simp only [q11EdgeS005G007082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4388259767246739 : Int) * 156167458718561800 = (4388259767246739 : Int) * 156167458718561800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G007082C) = q11EdgeS005G007082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
