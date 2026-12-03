/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G018.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G018082X : Rat := ((12019086035773117093601 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082Y : Rat := ((300293065470000000 : Rat) / 1017195691380669649)
def q11EdgeS003G018082Xp : Rat := ((-335252948113800000 : Rat) / 1017195691380669649)
def q11EdgeS003G018082Yp : Rat := ((225062186673826650379 : Rat) / 203439138276133929800)
theorem q11EdgeS003G018082X_exact : ellXq q11LiteralS003G018082C = q11EdgeS003G018082X := by
  have hBridge1 : q11LiteralS003G018082C = N3.frac (982804308619330351) (1017195691380669649) := by simp only [q11LiteralS003G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10171956913806696490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (982804308619330351 : Int) * (10171956913806696490000 : Int) = (12563187477080899876833 : Int) * 10000 * 1017195691380669649 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G018082C) = N3.frac (12563187477080899876833) (10171956913806696490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10171956913806696490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5085978456903348245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10171956913806696490000 + (12563187477080899876833 : Int) * 10000) * (5085978456903348245000 : Int) = (12019086035773117093601 : Int) * 10000 * 10171956913806696490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G018082C)) = N3.frac (12019086035773117093601) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G018082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G018082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G018082C = N3.frac (12019086035773117093601) (5085978456903348245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := by simp only [q11EdgeS003G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5085978456903348245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5085978456903348245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12019086035773117093601 : Int) * 5085978456903348245000 = (12019086035773117093601 : Int) * 5085978456903348245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G018082C = q11EdgeS003G018082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G018082Y_exact : ellYq q11LiteralS003G018082S = q11EdgeS003G018082Y := by
  have hBridge1 : q11LiteralS003G018082S = N3.frac (262264686000000000) (1017195691380669649) := by simp only [q11LiteralS003G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (262264686000000000 : Int) * (1017195691380669649 : Int) = (300293065470000000 : Int) * 200 * 1017195691380669649 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G018082S) = N3.frac (300293065470000000) (1017195691380669649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G018082S = (((229 : Rat) / 200) * q11LiteralS003G018082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G018082S = N3.frac (300293065470000000) (1017195691380669649) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := by simp only [q11EdgeS003G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (300293065470000000 : Int) * 1017195691380669649 = (300293065470000000 : Int) * 1017195691380669649 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G018082S = q11EdgeS003G018082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G018082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G018082S = q11EdgeS003G018082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G018082S = N3.frac (262264686000000000) (1017195691380669649) := by simp only [q11LiteralS003G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (262264686000000000 : Int) * (1017195691380669649 : Int) = (-335252948113800000 : Int) * 10000 * 1017195691380669649 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G018082S) = N3.frac (-335252948113800000) (1017195691380669649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G018082Xp = N3.frac (-335252948113800000) (1017195691380669649) := by simp only [q11EdgeS003G018082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-335252948113800000 : Int) * 1017195691380669649 = (-335252948113800000 : Int) * 1017195691380669649 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G018082S) = q11EdgeS003G018082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G018082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G018082C = q11EdgeS003G018082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G018082C = N3.frac (982804308619330351) (1017195691380669649) := by simp only [q11LiteralS003G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (203439138276133929800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (982804308619330351 : Int) * (203439138276133929800 : Int) = (225062186673826650379 : Int) * 200 * 1017195691380669649 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G018082C) = N3.frac (225062186673826650379) (203439138276133929800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082Yp = N3.frac (225062186673826650379) (203439138276133929800) := by simp only [q11EdgeS003G018082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (203439138276133929800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (203439138276133929800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (225062186673826650379 : Int) * 203439138276133929800 = (225062186673826650379 : Int) * 203439138276133929800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G018082C) = q11EdgeS003G018082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
