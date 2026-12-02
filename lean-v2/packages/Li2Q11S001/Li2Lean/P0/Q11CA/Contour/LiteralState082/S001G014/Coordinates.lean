/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G014.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G014082X : Rat := ((30076715578353367961 : Rat) / 12521866988326445000)
def q11EdgeS001G014082Y : Rat := ((239450071500000 : Rat) / 2504373397665289)
def q11EdgeS001G014082Xp : Rat := ((-267326660610000 : Rat) / 2504373397665289)
def q11EdgeS001G014082Yp : Rat := ((571498491934648819 : Rat) / 500874679533057800)
theorem q11EdgeS001G014082X_exact : ellXq q11LiteralS001G014082C = q11EdgeS001G014082X := by
  have hBridge1 : q11LiteralS001G014082C = N3.frac (2495626602334711) (2504373397665289) := by simp only [q11LiteralS001G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (25043733976652890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (2495626602334711 : Int) * (25043733976652890000 : Int) = (31901594857644610713 : Int) * 10000 * 2504373397665289 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G014082C) = N3.frac (31901594857644610713) (25043733976652890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25043733976652890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12521866988326445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 25043733976652890000 + (31901594857644610713 : Int) * 10000) * (12521866988326445000 : Int) = (30076715578353367961 : Int) * 10000 * 25043733976652890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G014082C)) = N3.frac (30076715578353367961) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G014082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G014082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G014082C = N3.frac (30076715578353367961) (12521866988326445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := by simp only [q11EdgeS001G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (12521866988326445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12521866988326445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (30076715578353367961 : Int) * 12521866988326445000 = (30076715578353367961 : Int) * 12521866988326445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G014082C = q11EdgeS001G014082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G014082Y_exact : ellYq q11LiteralS001G014082S = q11EdgeS001G014082Y := by
  have hBridge1 : q11LiteralS001G014082S = N3.frac (209126700000000) (2504373397665289) := by simp only [q11LiteralS001G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (209126700000000 : Int) * (2504373397665289 : Int) = (239450071500000 : Int) * 200 * 2504373397665289 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G014082S) = N3.frac (239450071500000) (2504373397665289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G014082S = (((229 : Rat) / 200) * q11LiteralS001G014082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G014082S = N3.frac (239450071500000) (2504373397665289) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := by simp only [q11EdgeS001G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (239450071500000 : Int) * 2504373397665289 = (239450071500000 : Int) * 2504373397665289 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G014082S = q11EdgeS001G014082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G014082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G014082S = q11EdgeS001G014082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G014082S = N3.frac (209126700000000) (2504373397665289) := by simp only [q11LiteralS001G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (209126700000000 : Int) * (2504373397665289 : Int) = (-267326660610000 : Int) * 10000 * 2504373397665289 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G014082S) = N3.frac (-267326660610000) (2504373397665289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G014082Xp = N3.frac (-267326660610000) (2504373397665289) := by simp only [q11EdgeS001G014082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-267326660610000 : Int) * 2504373397665289 = (-267326660610000 : Int) * 2504373397665289 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G014082S) = q11EdgeS001G014082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G014082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G014082C = q11EdgeS001G014082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G014082C = N3.frac (2495626602334711) (2504373397665289) := by simp only [q11LiteralS001G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2504373397665289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (500874679533057800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2495626602334711 : Int) * (500874679533057800 : Int) = (571498491934648819 : Int) * 200 * 2504373397665289 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G014082C) = N3.frac (571498491934648819) (500874679533057800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082Yp = N3.frac (571498491934648819) (500874679533057800) := by simp only [q11EdgeS001G014082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (500874679533057800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (500874679533057800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (571498491934648819 : Int) * 500874679533057800 = (571498491934648819 : Int) * 500874679533057800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G014082C) = q11EdgeS001G014082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
