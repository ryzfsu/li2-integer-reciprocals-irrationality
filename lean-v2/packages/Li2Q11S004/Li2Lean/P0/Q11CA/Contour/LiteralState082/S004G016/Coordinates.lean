/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G016.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G016082X : Rat := ((11381132437436441 : Rat) / 5390721366076250)
def q11EdgeS004G016082Y : Rat := ((6311866171875 : Rat) / 8625154185722)
def q11EdgeS004G016082Xp : Rat := ((-14093377340625 : Rat) / 17250308371444)
def q11EdgeS004G016082Yp : Rat := ((759551193391081 : Rat) / 862515418572200)
theorem q11EdgeS004G016082X_exact : ellXq q11LiteralS004G016082C = q11EdgeS004G016082X := by
  have hBridge1 : q11LiteralS004G016082C = N3.frac (3316817438389) (4312577092861) := by simp only [q11LiteralS004G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4312577092861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (43125770928610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (3316817438389 : Int) * (43125770928610000 : Int) = (42398877314926587 : Int) * 10000 * 4312577092861 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G016082C) = N3.frac (42398877314926587) (43125770928610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (43125770928610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5390721366076250 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 43125770928610000 + (42398877314926587 : Int) * 10000) * (5390721366076250 : Int) = (11381132437436441 : Int) * 10000 * 43125770928610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G016082C)) = N3.frac (11381132437436441) (5390721366076250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G016082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G016082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G016082C = N3.frac (11381132437436441) (5390721366076250) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := by simp only [q11EdgeS004G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5390721366076250 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5390721366076250 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11381132437436441 : Int) * 5390721366076250 = (11381132437436441 : Int) * 5390721366076250 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G016082C = q11EdgeS004G016082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G016082Y_exact : ellYq q11LiteralS004G016082S = q11EdgeS004G016082Y := by
  have hBridge1 : q11LiteralS004G016082S = N3.frac (2756273437500) (4312577092861) := by simp only [q11LiteralS004G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4312577092861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8625154185722 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2756273437500 : Int) * (8625154185722 : Int) = (6311866171875 : Int) * 200 * 4312577092861 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G016082S) = N3.frac (6311866171875) (8625154185722) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G016082S = (((229 : Rat) / 200) * q11LiteralS004G016082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G016082S = N3.frac (6311866171875) (8625154185722) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := by simp only [q11EdgeS004G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (8625154185722 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8625154185722 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6311866171875 : Int) * 8625154185722 = (6311866171875 : Int) * 8625154185722 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G016082S = q11EdgeS004G016082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G016082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G016082S = q11EdgeS004G016082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G016082S = N3.frac (2756273437500) (4312577092861) := by simp only [q11LiteralS004G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4312577092861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17250308371444 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2756273437500 : Int) * (17250308371444 : Int) = (-14093377340625 : Int) * 10000 * 4312577092861 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G016082S) = N3.frac (-14093377340625) (17250308371444) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G016082Xp = N3.frac (-14093377340625) (17250308371444) := by simp only [q11EdgeS004G016082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17250308371444 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17250308371444 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-14093377340625 : Int) * 17250308371444 = (-14093377340625 : Int) * 17250308371444 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G016082S) = q11EdgeS004G016082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G016082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G016082C = q11EdgeS004G016082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G016082C = N3.frac (3316817438389) (4312577092861) := by simp only [q11LiteralS004G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4312577092861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (862515418572200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3316817438389 : Int) * (862515418572200 : Int) = (759551193391081 : Int) * 200 * 4312577092861 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G016082C) = N3.frac (759551193391081) (862515418572200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082Yp = N3.frac (759551193391081) (862515418572200) := by simp only [q11EdgeS004G016082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (862515418572200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (862515418572200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (759551193391081 : Int) * 862515418572200 = (759551193391081 : Int) * 862515418572200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G016082C) = q11EdgeS004G016082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
