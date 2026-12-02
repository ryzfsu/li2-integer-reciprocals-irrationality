/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G036.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G036082X : Rat := ((187391164002014013649 : Rat) / 82178501983928005000)
def q11EdgeS003G036082Y : Rat := ((8150339286250000 : Rat) / 16435700396785601)
def q11EdgeS003G036082Xp : Rat := ((-9099195379575000 : Rat) / 16435700396785601)
def q11EdgeS003G036082Yp : Rat := ((3392474609136097371 : Rat) / 3287140079357120200)
theorem q11EdgeS003G036082X_exact : ellXq q11LiteralS003G036082C = q11EdgeS003G036082X := by
  have hBridge1 : q11LiteralS003G036082C = N3.frac (14814299603214399) (16435700396785601) := by simp only [q11LiteralS003G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (164357003967856010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (14814299603214399 : Int) * (164357003967856010000 : Int) = (189371191827889662417 : Int) * 10000 * 16435700396785601 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G036082C) = N3.frac (189371191827889662417) (164357003967856010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (164357003967856010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (82178501983928005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 164357003967856010000 + (189371191827889662417 : Int) * 10000) * (82178501983928005000 : Int) = (187391164002014013649 : Int) * 10000 * 164357003967856010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G036082C)) = N3.frac (187391164002014013649) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G036082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G036082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G036082C = N3.frac (187391164002014013649) (82178501983928005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := by simp only [q11EdgeS003G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (82178501983928005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82178501983928005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187391164002014013649 : Int) * 82178501983928005000 = (187391164002014013649 : Int) * 82178501983928005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G036082C = q11EdgeS003G036082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G036082Y_exact : ellYq q11LiteralS003G036082S = q11EdgeS003G036082Y := by
  have hBridge1 : q11LiteralS003G036082S = N3.frac (7118200250000000) (16435700396785601) := by simp only [q11LiteralS003G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (7118200250000000 : Int) * (16435700396785601 : Int) = (8150339286250000 : Int) * 200 * 16435700396785601 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G036082S) = N3.frac (8150339286250000) (16435700396785601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G036082S = (((229 : Rat) / 200) * q11LiteralS003G036082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G036082S = N3.frac (8150339286250000) (16435700396785601) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := by simp only [q11EdgeS003G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8150339286250000 : Int) * 16435700396785601 = (8150339286250000 : Int) * 16435700396785601 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G036082S = q11EdgeS003G036082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G036082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G036082S = q11EdgeS003G036082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G036082S = N3.frac (7118200250000000) (16435700396785601) := by simp only [q11LiteralS003G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (7118200250000000 : Int) * (16435700396785601 : Int) = (-9099195379575000 : Int) * 10000 * 16435700396785601 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G036082S) = N3.frac (-9099195379575000) (16435700396785601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G036082Xp = N3.frac (-9099195379575000) (16435700396785601) := by simp only [q11EdgeS003G036082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-9099195379575000 : Int) * 16435700396785601 = (-9099195379575000 : Int) * 16435700396785601 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G036082S) = q11EdgeS003G036082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G036082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G036082C = q11EdgeS003G036082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G036082C = N3.frac (14814299603214399) (16435700396785601) := by simp only [q11LiteralS003G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16435700396785601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3287140079357120200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (14814299603214399 : Int) * (3287140079357120200 : Int) = (3392474609136097371 : Int) * 200 * 16435700396785601 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G036082C) = N3.frac (3392474609136097371) (3287140079357120200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082Yp = N3.frac (3392474609136097371) (3287140079357120200) := by simp only [q11EdgeS003G036082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3287140079357120200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3287140079357120200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3392474609136097371 : Int) * 3287140079357120200 = (3392474609136097371 : Int) * 3287140079357120200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G036082C) = q11EdgeS003G036082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
