/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G022.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G022082X : Rat := ((12016505901741412465729 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082Y : Rat := ((328926350690000000 : Rat) / 1020631289292393521)
def q11EdgeS003G022082Xp : Rat := ((-367219697892600000 : Rat) / 1020631289292393521)
def q11EdgeS003G022082Yp : Rat := ((224275434752041883691 : Rat) / 204126257858478704200)
theorem q11EdgeS003G022082X_exact : ellXq q11LiteralS003G022082C = q11EdgeS003G022082X := by
  have hBridge1 : q11LiteralS003G022082C = N3.frac (979368710707606479) (1020631289292393521) := by simp only [q11LiteralS003G022082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10206312892923935210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (979368710707606479 : Int) * (10206312892923935210000 : Int) = (12519270228975333621057 : Int) * 10000 * 1020631289292393521 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G022082C) = N3.frac (12519270228975333621057) (10206312892923935210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10206312892923935210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5103156446461967605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10206312892923935210000 + (12519270228975333621057 : Int) * 10000) * (5103156446461967605000 : Int) = (12016505901741412465729 : Int) * 10000 * 10206312892923935210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G022082C)) = N3.frac (12016505901741412465729) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G022082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G022082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G022082C = N3.frac (12016505901741412465729) (5103156446461967605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := by simp only [q11EdgeS003G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5103156446461967605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5103156446461967605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12016505901741412465729 : Int) * 5103156446461967605000 = (12016505901741412465729 : Int) * 5103156446461967605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G022082C = q11EdgeS003G022082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G022082Y_exact : ellYq q11LiteralS003G022082S = q11EdgeS003G022082Y := by
  have hBridge1 : q11LiteralS003G022082S = N3.frac (287271922000000000) (1020631289292393521) := by simp only [q11LiteralS003G022082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (287271922000000000 : Int) * (1020631289292393521 : Int) = (328926350690000000 : Int) * 200 * 1020631289292393521 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G022082S) = N3.frac (328926350690000000) (1020631289292393521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G022082S = (((229 : Rat) / 200) * q11LiteralS003G022082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G022082S = N3.frac (328926350690000000) (1020631289292393521) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := by simp only [q11EdgeS003G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (328926350690000000 : Int) * 1020631289292393521 = (328926350690000000 : Int) * 1020631289292393521 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G022082S = q11EdgeS003G022082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G022082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G022082S = q11EdgeS003G022082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G022082S = N3.frac (287271922000000000) (1020631289292393521) := by simp only [q11LiteralS003G022082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (287271922000000000 : Int) * (1020631289292393521 : Int) = (-367219697892600000 : Int) * 10000 * 1020631289292393521 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G022082S) = N3.frac (-367219697892600000) (1020631289292393521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G022082Xp = N3.frac (-367219697892600000) (1020631289292393521) := by simp only [q11EdgeS003G022082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-367219697892600000 : Int) * 1020631289292393521 = (-367219697892600000 : Int) * 1020631289292393521 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G022082S) = q11EdgeS003G022082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G022082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G022082C = q11EdgeS003G022082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G022082C = N3.frac (979368710707606479) (1020631289292393521) := by simp only [q11LiteralS003G022082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (204126257858478704200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (979368710707606479 : Int) * (204126257858478704200 : Int) = (224275434752041883691 : Int) * 200 * 1020631289292393521 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G022082C) = N3.frac (224275434752041883691) (204126257858478704200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082Yp = N3.frac (224275434752041883691) (204126257858478704200) := by simp only [q11EdgeS003G022082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (204126257858478704200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (204126257858478704200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (224275434752041883691 : Int) * 204126257858478704200 = (224275434752041883691 : Int) * 204126257858478704200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G022082C) = q11EdgeS003G022082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
