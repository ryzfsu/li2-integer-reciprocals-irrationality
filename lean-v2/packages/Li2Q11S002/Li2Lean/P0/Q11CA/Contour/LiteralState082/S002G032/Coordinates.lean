/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G032.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G032082X : Rat := ((12026380673951544146041 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082Y : Rat := ((198087754870000000 : Rat) / 1007482458120447209)
def q11EdgeS002G032082Xp : Rat := ((-221148975589800000 : Rat) / 1007482458120447209)
def q11EdgeS002G032082Yp : Rat := ((227286517090417589139 : Rat) / 201496491624089441800)
theorem q11EdgeS002G032082X_exact : ellXq q11LiteralS002G032082C = q11EdgeS002G032082X := by
  have hBridge1 : q11LiteralS002G032082C = N3.frac (992517541879552791) (1007482458120447209) := by simp only [q11LiteralS002G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10074824581204472090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (992517541879552791 : Int) * (10074824581204472090000 : Int) = (12687351737846323327353 : Int) * 10000 * 1007482458120447209 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G032082C) = N3.frac (12687351737846323327353) (10074824581204472090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10074824581204472090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5037412290602236045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10074824581204472090000 + (12687351737846323327353 : Int) * 10000) * (5037412290602236045000 : Int) = (12026380673951544146041 : Int) * 10000 * 10074824581204472090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G032082C)) = N3.frac (12026380673951544146041) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G032082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G032082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G032082C = N3.frac (12026380673951544146041) (5037412290602236045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := by simp only [q11EdgeS002G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5037412290602236045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5037412290602236045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12026380673951544146041 : Int) * 5037412290602236045000 = (12026380673951544146041 : Int) * 5037412290602236045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G032082C = q11EdgeS002G032082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G032082Y_exact : ellYq q11LiteralS002G032082S = q11EdgeS002G032082Y := by
  have hBridge1 : q11LiteralS002G032082S = N3.frac (173002406000000000) (1007482458120447209) := by simp only [q11LiteralS002G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (173002406000000000 : Int) * (1007482458120447209 : Int) = (198087754870000000 : Int) * 200 * 1007482458120447209 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G032082S) = N3.frac (198087754870000000) (1007482458120447209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G032082S = (((229 : Rat) / 200) * q11LiteralS002G032082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G032082S = N3.frac (198087754870000000) (1007482458120447209) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := by simp only [q11EdgeS002G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (198087754870000000 : Int) * 1007482458120447209 = (198087754870000000 : Int) * 1007482458120447209 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G032082S = q11EdgeS002G032082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G032082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G032082S = q11EdgeS002G032082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G032082S = N3.frac (173002406000000000) (1007482458120447209) := by simp only [q11LiteralS002G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (173002406000000000 : Int) * (1007482458120447209 : Int) = (-221148975589800000 : Int) * 10000 * 1007482458120447209 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G032082S) = N3.frac (-221148975589800000) (1007482458120447209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G032082Xp = N3.frac (-221148975589800000) (1007482458120447209) := by simp only [q11EdgeS002G032082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-221148975589800000 : Int) * 1007482458120447209 = (-221148975589800000 : Int) * 1007482458120447209 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G032082S) = q11EdgeS002G032082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G032082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G032082C = q11EdgeS002G032082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G032082C = N3.frac (992517541879552791) (1007482458120447209) := by simp only [q11LiteralS002G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201496491624089441800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (992517541879552791 : Int) * (201496491624089441800 : Int) = (227286517090417589139 : Int) * 200 * 1007482458120447209 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G032082C) = N3.frac (227286517090417589139) (201496491624089441800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082Yp = N3.frac (227286517090417589139) (201496491624089441800) := by simp only [q11EdgeS002G032082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201496491624089441800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201496491624089441800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227286517090417589139 : Int) * 201496491624089441800 = (227286517090417589139 : Int) * 201496491624089441800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G032082C) = q11EdgeS002G032082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
