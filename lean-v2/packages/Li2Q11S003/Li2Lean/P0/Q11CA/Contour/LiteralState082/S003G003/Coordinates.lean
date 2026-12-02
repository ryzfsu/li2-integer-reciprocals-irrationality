/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G003.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G003082X : Rat := ((751576320960960644969 : Rat) / 315320765905721405000)
def q11EdgeS003G003082Y : Rat := ((13597967902500000 : Rat) / 63064153181144281)
def q11EdgeS003G003082Xp : Rat := ((-15181032637350000 : Rat) / 63064153181144281)
def q11EdgeS003G003082Yp : Rat := ((14183308921517959651 : Rat) / 12612830636228856200)
theorem q11EdgeS003G003082X_exact : ellXq q11LiteralS003G003082C = q11EdgeS003G003082X := by
  have hBridge1 : q11LiteralS003G003082C = N3.frac (61935846818855719) (63064153181144281) := by simp only [q11LiteralS003G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (630641531811442810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (61935846818855719 : Int) * (630641531811442810000 : Int) = (791725929885432655977 : Int) * 10000 * 63064153181144281 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G003082C) = N3.frac (791725929885432655977) (630641531811442810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (630641531811442810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (315320765905721405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 630641531811442810000 + (791725929885432655977 : Int) * 10000) * (315320765905721405000 : Int) = (751576320960960644969 : Int) * 10000 * 630641531811442810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G003082C)) = N3.frac (751576320960960644969) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G003082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G003082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G003082C = N3.frac (751576320960960644969) (315320765905721405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := by simp only [q11EdgeS003G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (315320765905721405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (315320765905721405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751576320960960644969 : Int) * 315320765905721405000 = (751576320960960644969 : Int) * 315320765905721405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G003082C = q11EdgeS003G003082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G003082Y_exact : ellYq q11LiteralS003G003082S = q11EdgeS003G003082Y := by
  have hBridge1 : q11LiteralS003G003082S = N3.frac (11875954500000000) (63064153181144281) := by simp only [q11LiteralS003G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (11875954500000000 : Int) * (63064153181144281 : Int) = (13597967902500000 : Int) * 200 * 63064153181144281 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G003082S) = N3.frac (13597967902500000) (63064153181144281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G003082S = (((229 : Rat) / 200) * q11LiteralS003G003082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G003082S = N3.frac (13597967902500000) (63064153181144281) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := by simp only [q11EdgeS003G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13597967902500000 : Int) * 63064153181144281 = (13597967902500000 : Int) * 63064153181144281 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G003082S = q11EdgeS003G003082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G003082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G003082S = q11EdgeS003G003082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G003082S = N3.frac (11875954500000000) (63064153181144281) := by simp only [q11LiteralS003G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (11875954500000000 : Int) * (63064153181144281 : Int) = (-15181032637350000 : Int) * 10000 * 63064153181144281 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G003082S) = N3.frac (-15181032637350000) (63064153181144281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G003082Xp = N3.frac (-15181032637350000) (63064153181144281) := by simp only [q11EdgeS003G003082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-15181032637350000 : Int) * 63064153181144281 = (-15181032637350000 : Int) * 63064153181144281 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G003082S) = q11EdgeS003G003082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G003082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G003082C = q11EdgeS003G003082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G003082C = N3.frac (61935846818855719) (63064153181144281) := by simp only [q11LiteralS003G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63064153181144281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12612830636228856200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (61935846818855719 : Int) * (12612830636228856200 : Int) = (14183308921517959651 : Int) * 200 * 63064153181144281 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G003082C) = N3.frac (14183308921517959651) (12612830636228856200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082Yp = N3.frac (14183308921517959651) (12612830636228856200) := by simp only [q11EdgeS003G003082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12612830636228856200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12612830636228856200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14183308921517959651 : Int) * 12612830636228856200 = (14183308921517959651 : Int) * 12612830636228856200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G003082C) = q11EdgeS003G003082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
