/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G001.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G001082X : Rat := ((12025440181895960822161 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082Y : Rat := ((214023475570000000 : Rat) / 1008734777768361089)
def q11EdgeS003G001082Xp : Rat := ((-238939920367800000 : Rat) / 1008734777768361089)
def q11EdgeS003G001082Yp : Rat := ((226999735891045310619 : Rat) / 201746955553672217800)
theorem q11EdgeS003G001082X_exact : ellXq q11LiteralS003G001082C = q11EdgeS003G001082X := by
  have hBridge1 : q11LiteralS003G001082C = N3.frac (991265222231638911) (1008734777768361089) := by simp only [q11LiteralS003G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10087347777683610890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (991265222231638911 : Int) * (10087347777683610890000 : Int) = (12671343335787040199313 : Int) * 10000 * 1008734777768361089 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G001082C) = N3.frac (12671343335787040199313) (10087347777683610890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10087347777683610890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5043673888841805445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10087347777683610890000 + (12671343335787040199313 : Int) * 10000) * (5043673888841805445000 : Int) = (12025440181895960822161 : Int) * 10000 * 10087347777683610890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G001082C)) = N3.frac (12025440181895960822161) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G001082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G001082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G001082C = N3.frac (12025440181895960822161) (5043673888841805445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := by simp only [q11EdgeS003G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5043673888841805445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5043673888841805445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12025440181895960822161 : Int) * 5043673888841805445000 = (12025440181895960822161 : Int) * 5043673888841805445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G001082C = q11EdgeS003G001082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G001082Y_exact : ellYq q11LiteralS003G001082S = q11EdgeS003G001082Y := by
  have hBridge1 : q11LiteralS003G001082S = N3.frac (186920066000000000) (1008734777768361089) := by simp only [q11LiteralS003G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (186920066000000000 : Int) * (1008734777768361089 : Int) = (214023475570000000 : Int) * 200 * 1008734777768361089 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G001082S) = N3.frac (214023475570000000) (1008734777768361089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G001082S = (((229 : Rat) / 200) * q11LiteralS003G001082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G001082S = N3.frac (214023475570000000) (1008734777768361089) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := by simp only [q11EdgeS003G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (214023475570000000 : Int) * 1008734777768361089 = (214023475570000000 : Int) * 1008734777768361089 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G001082S = q11EdgeS003G001082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G001082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G001082S = q11EdgeS003G001082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G001082S = N3.frac (186920066000000000) (1008734777768361089) := by simp only [q11LiteralS003G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (186920066000000000 : Int) * (1008734777768361089 : Int) = (-238939920367800000 : Int) * 10000 * 1008734777768361089 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G001082S) = N3.frac (-238939920367800000) (1008734777768361089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G001082Xp = N3.frac (-238939920367800000) (1008734777768361089) := by simp only [q11EdgeS003G001082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-238939920367800000 : Int) * 1008734777768361089 = (-238939920367800000 : Int) * 1008734777768361089 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G001082S) = q11EdgeS003G001082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G001082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G001082C = q11EdgeS003G001082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G001082C = N3.frac (991265222231638911) (1008734777768361089) := by simp only [q11LiteralS003G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201746955553672217800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (991265222231638911 : Int) * (201746955553672217800 : Int) = (226999735891045310619 : Int) * 200 * 1008734777768361089 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G001082C) = N3.frac (226999735891045310619) (201746955553672217800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082Yp = N3.frac (226999735891045310619) (201746955553672217800) := by simp only [q11EdgeS003G001082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201746955553672217800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201746955553672217800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (226999735891045310619 : Int) * 201746955553672217800 = (226999735891045310619 : Int) * 201746955553672217800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G001082C) = q11EdgeS003G001082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
