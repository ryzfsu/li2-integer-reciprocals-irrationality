/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G014.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G014082X : Rat := ((11941334343497851797041 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082Y : Rat := ((795677210130000000 : Rat) / 1120726573238546209)
def q11EdgeS004G014082Xp : Rat := ((-888309325510200000 : Rat) / 1120726573238546209)
def q11EdgeS004G014082Yp : Rat := ((201353614728372918139 : Rat) / 224145314647709241800)
theorem q11EdgeS004G014082X_exact : ellXq q11LiteralS004G014082C = q11EdgeS004G014082X := by
  have hBridge1 : q11LiteralS004G014082C = N3.frac (879273426761453791) (1120726573238546209) := by simp only [q11LiteralS004G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (11207265732385462090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (879273426761453791 : Int) * (11207265732385462090000 : Int) = (11239752214291663810353 : Int) * 10000 * 1120726573238546209 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G014082C) = N3.frac (11239752214291663810353) (11207265732385462090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11207265732385462090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5603632866192731045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 11207265732385462090000 + (11239752214291663810353 : Int) * 10000) * (5603632866192731045000 : Int) = (11941334343497851797041 : Int) * 10000 * 11207265732385462090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G014082C)) = N3.frac (11941334343497851797041) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G014082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G014082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G014082C = N3.frac (11941334343497851797041) (5603632866192731045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := by simp only [q11EdgeS004G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5603632866192731045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5603632866192731045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11941334343497851797041 : Int) * 5603632866192731045000 = (11941334343497851797041 : Int) * 5603632866192731045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G014082C = q11EdgeS004G014082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G014082Y_exact : ellYq q11LiteralS004G014082S = q11EdgeS004G014082Y := by
  have hBridge1 : q11LiteralS004G014082S = N3.frac (694914594000000000) (1120726573238546209) := by simp only [q11LiteralS004G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (694914594000000000 : Int) * (1120726573238546209 : Int) = (795677210130000000 : Int) * 200 * 1120726573238546209 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G014082S) = N3.frac (795677210130000000) (1120726573238546209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G014082S = (((229 : Rat) / 200) * q11LiteralS004G014082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G014082S = N3.frac (795677210130000000) (1120726573238546209) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := by simp only [q11EdgeS004G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (795677210130000000 : Int) * 1120726573238546209 = (795677210130000000 : Int) * 1120726573238546209 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G014082S = q11EdgeS004G014082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G014082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G014082S = q11EdgeS004G014082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G014082S = N3.frac (694914594000000000) (1120726573238546209) := by simp only [q11LiteralS004G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (694914594000000000 : Int) * (1120726573238546209 : Int) = (-888309325510200000 : Int) * 10000 * 1120726573238546209 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G014082S) = N3.frac (-888309325510200000) (1120726573238546209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G014082Xp = N3.frac (-888309325510200000) (1120726573238546209) := by simp only [q11EdgeS004G014082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-888309325510200000 : Int) * 1120726573238546209 = (-888309325510200000 : Int) * 1120726573238546209 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G014082S) = q11EdgeS004G014082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G014082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G014082C = q11EdgeS004G014082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G014082C = N3.frac (879273426761453791) (1120726573238546209) := by simp only [q11LiteralS004G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (224145314647709241800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (879273426761453791 : Int) * (224145314647709241800 : Int) = (201353614728372918139 : Int) * 200 * 1120726573238546209 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G014082C) = N3.frac (201353614728372918139) (224145314647709241800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082Yp = N3.frac (201353614728372918139) (224145314647709241800) := by simp only [q11EdgeS004G014082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (224145314647709241800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (224145314647709241800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (201353614728372918139 : Int) * 224145314647709241800 = (201353614728372918139 : Int) * 224145314647709241800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G014082C) = q11EdgeS004G014082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
