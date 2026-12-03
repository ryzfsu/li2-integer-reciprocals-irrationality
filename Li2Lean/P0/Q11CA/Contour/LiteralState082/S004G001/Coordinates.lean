/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G001.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G001082X : Rat := ((11981118612592591262729 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082Y : Rat := ((596066873190000000 : Rat) / 1067751514523846521)
def q11EdgeS004G001082Xp : Rat := ((-665460510042600000 : Rat) / 1067751514523846521)
def q11EdgeS004G001082Yp : Rat := ((213484903174039146691 : Rat) / 213550302904769304200)
theorem q11EdgeS004G001082X_exact : ellXq q11LiteralS004G001082C = q11EdgeS004G001082X := by
  have hBridge1 : q11LiteralS004G001082C = N3.frac (932248485476153479) (1067751514523846521) := by simp only [q11LiteralS004G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10677515145238465210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (932248485476153479 : Int) * (10677515145238465210000 : Int) = (11916932389841669922057 : Int) * 10000 * 1067751514523846521 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G001082C) = N3.frac (11916932389841669922057) (10677515145238465210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10677515145238465210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5338757572619232605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10677515145238465210000 + (11916932389841669922057 : Int) * 10000) * (5338757572619232605000 : Int) = (11981118612592591262729 : Int) * 10000 * 10677515145238465210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G001082C)) = N3.frac (11981118612592591262729) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G001082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G001082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G001082C = N3.frac (11981118612592591262729) (5338757572619232605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := by simp only [q11EdgeS004G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5338757572619232605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5338757572619232605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11981118612592591262729 : Int) * 5338757572619232605000 = (11981118612592591262729 : Int) * 5338757572619232605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G001082C = q11EdgeS004G001082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G001082Y_exact : ellYq q11LiteralS004G001082S = q11EdgeS004G001082Y := by
  have hBridge1 : q11LiteralS004G001082S = N3.frac (520582422000000000) (1067751514523846521) := by simp only [q11LiteralS004G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (520582422000000000 : Int) * (1067751514523846521 : Int) = (596066873190000000 : Int) * 200 * 1067751514523846521 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G001082S) = N3.frac (596066873190000000) (1067751514523846521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G001082S = (((229 : Rat) / 200) * q11LiteralS004G001082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G001082S = N3.frac (596066873190000000) (1067751514523846521) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := by simp only [q11EdgeS004G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (596066873190000000 : Int) * 1067751514523846521 = (596066873190000000 : Int) * 1067751514523846521 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G001082S = q11EdgeS004G001082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G001082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G001082S = q11EdgeS004G001082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G001082S = N3.frac (520582422000000000) (1067751514523846521) := by simp only [q11LiteralS004G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (520582422000000000 : Int) * (1067751514523846521 : Int) = (-665460510042600000 : Int) * 10000 * 1067751514523846521 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G001082S) = N3.frac (-665460510042600000) (1067751514523846521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G001082Xp = N3.frac (-665460510042600000) (1067751514523846521) := by simp only [q11EdgeS004G001082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-665460510042600000 : Int) * 1067751514523846521 = (-665460510042600000 : Int) * 1067751514523846521 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G001082S) = q11EdgeS004G001082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G001082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G001082C = q11EdgeS004G001082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G001082C = N3.frac (932248485476153479) (1067751514523846521) := by simp only [q11LiteralS004G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213550302904769304200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (932248485476153479 : Int) * (213550302904769304200 : Int) = (213484903174039146691 : Int) * 200 * 1067751514523846521 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G001082C) = N3.frac (213484903174039146691) (213550302904769304200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082Yp = N3.frac (213484903174039146691) (213550302904769304200) := by simp only [q11EdgeS004G001082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213550302904769304200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213550302904769304200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (213484903174039146691 : Int) * 213550302904769304200 = (213484903174039146691 : Int) * 213550302904769304200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G001082C) = q11EdgeS004G001082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
