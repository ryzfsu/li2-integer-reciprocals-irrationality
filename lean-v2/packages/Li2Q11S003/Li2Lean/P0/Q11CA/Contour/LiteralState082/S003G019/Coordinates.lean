/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G019.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G019082X : Rat := ((3004615951934666144681 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082Y : Rat := ((76860601635000000 : Rat) / 254506056012428569)
def q11EdgeS003G019082Xp : Rat := ((-85808652462900000 : Rat) / 254506056012428569)
def q11EdgeS003G019082Yp : Rat := ((56218113173153857699 : Rat) / 50901211202485713800)
theorem q11EdgeS003G019082X_exact : ellXq q11LiteralS003G019082C = q11EdgeS003G019082X := by
  have hBridge1 : q11LiteralS003G019082C = N3.frac (245493943987571431) (254506056012428569) := by simp only [q11LiteralS003G019082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2545060560124285690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (245493943987571431 : Int) * (2545060560124285690000 : Int) = (3138149085993125602473 : Int) * 10000 * 254506056012428569 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G019082C) = N3.frac (3138149085993125602473) (2545060560124285690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2545060560124285690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1272530280062142845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2545060560124285690000 + (3138149085993125602473 : Int) * 10000) * (1272530280062142845000 : Int) = (3004615951934666144681 : Int) * 10000 * 2545060560124285690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G019082C)) = N3.frac (3004615951934666144681) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G019082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G019082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G019082C = N3.frac (3004615951934666144681) (1272530280062142845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := by simp only [q11EdgeS003G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1272530280062142845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1272530280062142845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3004615951934666144681 : Int) * 1272530280062142845000 = (3004615951934666144681 : Int) * 1272530280062142845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G019082C = q11EdgeS003G019082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G019082Y_exact : ellYq q11LiteralS003G019082S = q11EdgeS003G019082Y := by
  have hBridge1 : q11LiteralS003G019082S = N3.frac (67127163000000000) (254506056012428569) := by simp only [q11LiteralS003G019082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (67127163000000000 : Int) * (254506056012428569 : Int) = (76860601635000000 : Int) * 200 * 254506056012428569 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G019082S) = N3.frac (76860601635000000) (254506056012428569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G019082S = (((229 : Rat) / 200) * q11LiteralS003G019082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G019082S = N3.frac (76860601635000000) (254506056012428569) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := by simp only [q11EdgeS003G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76860601635000000 : Int) * 254506056012428569 = (76860601635000000 : Int) * 254506056012428569 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G019082S = q11EdgeS003G019082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G019082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G019082S = q11EdgeS003G019082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G019082S = N3.frac (67127163000000000) (254506056012428569) := by simp only [q11LiteralS003G019082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (67127163000000000 : Int) * (254506056012428569 : Int) = (-85808652462900000 : Int) * 10000 * 254506056012428569 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G019082S) = N3.frac (-85808652462900000) (254506056012428569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G019082Xp = N3.frac (-85808652462900000) (254506056012428569) := by simp only [q11EdgeS003G019082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-85808652462900000 : Int) * 254506056012428569 = (-85808652462900000 : Int) * 254506056012428569 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G019082S) = q11EdgeS003G019082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G019082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G019082C = q11EdgeS003G019082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G019082C = N3.frac (245493943987571431) (254506056012428569) := by simp only [q11LiteralS003G019082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (254506056012428569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50901211202485713800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (245493943987571431 : Int) * (50901211202485713800 : Int) = (56218113173153857699 : Int) * 200 * 254506056012428569 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G019082C) = N3.frac (56218113173153857699) (50901211202485713800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082Yp = N3.frac (56218113173153857699) (50901211202485713800) := by simp only [q11EdgeS003G019082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50901211202485713800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50901211202485713800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56218113173153857699 : Int) * 50901211202485713800 = (56218113173153857699 : Int) * 50901211202485713800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G019082C) = q11EdgeS003G019082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
