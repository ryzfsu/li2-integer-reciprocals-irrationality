/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G005.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G005082X : Rat := ((120249984260451965489 : Rat) / 50466150063568805000)
def q11EdgeS003G005082Y : Rat := ((2211125301000000 : Rat) / 10093230012713761)
def q11EdgeS003G005082Xp : Rat := ((-2468542770540000 : Rat) / 10093230012713761)
def q11EdgeS003G005082Yp : Rat := ((2268650327088548731 : Rat) / 2018646002542752200)
theorem q11EdgeS003G005082X_exact : ellXq q11LiteralS003G005082C = q11EdgeS003G005082X := by
  have hBridge1 : q11LiteralS003G005082C = N3.frac (9906769987286239) (10093230012713761) := by simp only [q11LiteralS003G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (100932300127137610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (9906769987286239 : Int) * (100932300127137610000 : Int) = (126638240747479993137 : Int) * 10000 * 10093230012713761 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G005082C) = N3.frac (126638240747479993137) (100932300127137610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (100932300127137610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (50466150063568805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 100932300127137610000 + (126638240747479993137 : Int) * 10000) * (50466150063568805000 : Int) = (120249984260451965489 : Int) * 10000 * 100932300127137610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G005082C)) = N3.frac (120249984260451965489) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G005082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G005082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G005082C = N3.frac (120249984260451965489) (50466150063568805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := by simp only [q11EdgeS003G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (50466150063568805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50466150063568805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (120249984260451965489 : Int) * 50466150063568805000 = (120249984260451965489 : Int) * 50466150063568805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G005082C = q11EdgeS003G005082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G005082Y_exact : ellYq q11LiteralS003G005082S = q11EdgeS003G005082Y := by
  have hBridge1 : q11LiteralS003G005082S = N3.frac (1931113800000000) (10093230012713761) := by simp only [q11LiteralS003G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1931113800000000 : Int) * (10093230012713761 : Int) = (2211125301000000 : Int) * 200 * 10093230012713761 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G005082S) = N3.frac (2211125301000000) (10093230012713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G005082S = (((229 : Rat) / 200) * q11LiteralS003G005082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G005082S = N3.frac (2211125301000000) (10093230012713761) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := by simp only [q11EdgeS003G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2211125301000000 : Int) * 10093230012713761 = (2211125301000000 : Int) * 10093230012713761 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G005082S = q11EdgeS003G005082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G005082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G005082S = q11EdgeS003G005082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G005082S = N3.frac (1931113800000000) (10093230012713761) := by simp only [q11LiteralS003G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1931113800000000 : Int) * (10093230012713761 : Int) = (-2468542770540000 : Int) * 10000 * 10093230012713761 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G005082S) = N3.frac (-2468542770540000) (10093230012713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G005082Xp = N3.frac (-2468542770540000) (10093230012713761) := by simp only [q11EdgeS003G005082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2468542770540000 : Int) * 10093230012713761 = (-2468542770540000 : Int) * 10093230012713761 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G005082S) = q11EdgeS003G005082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G005082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G005082C = q11EdgeS003G005082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G005082C = N3.frac (9906769987286239) (10093230012713761) := by simp only [q11LiteralS003G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (10093230012713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018646002542752200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (9906769987286239 : Int) * (2018646002542752200 : Int) = (2268650327088548731 : Int) * 200 * 10093230012713761 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G005082C) = N3.frac (2268650327088548731) (2018646002542752200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082Yp = N3.frac (2268650327088548731) (2018646002542752200) := by simp only [q11EdgeS003G005082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2018646002542752200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2018646002542752200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2268650327088548731 : Int) * 2018646002542752200 = (2268650327088548731 : Int) * 2018646002542752200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G005082C) = q11EdgeS003G005082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
