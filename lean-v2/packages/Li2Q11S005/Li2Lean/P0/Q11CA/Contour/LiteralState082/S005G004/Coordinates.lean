/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G004082X : Rat := ((718768366486428045409 : Rat) / 533749224457869205000)
def q11EdgeS005G004082Y : Rat := ((120429079647500000 : Rat) / 106749844891573841)
def q11EdgeS005G004082Xp : Rat := ((-134449338439650000 : Rat) / 106749844891573841)
def q11EdgeS005G004082Yp : Rat := ((4179285519829590411 : Rat) / 21349968978314768200)
theorem q11EdgeS005G004082X_exact : ellXq q11LiteralS005G004082C = q11EdgeS005G004082X := by
  have hBridge1 : q11LiteralS005G004082C = N3.frac (18250155108426159) (106749844891573841) := by simp only [q11LiteralS005G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1067498448915738410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (18250155108426159 : Int) * (1067498448915738410000 : Int) = (233291732751011590497 : Int) * 10000 * 106749844891573841 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G004082C) = N3.frac (233291732751011590497) (1067498448915738410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1067498448915738410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 1067498448915738410000 + (233291732751011590497 : Int) * 10000) * (533749224457869205000 : Int) = (718768366486428045409 : Int) * 10000 * 1067498448915738410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G004082C)) = N3.frac (718768366486428045409) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G004082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G004082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G004082C = N3.frac (718768366486428045409) (533749224457869205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (718768366486428045409 : Int) * 533749224457869205000 = (718768366486428045409 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G004082C = q11EdgeS005G004082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G004082Y_exact : ellYq q11LiteralS005G004082S = q11EdgeS005G004082Y := by
  have hBridge1 : q11LiteralS005G004082S = N3.frac (105178235500000000) (106749844891573841) := by simp only [q11LiteralS005G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (105178235500000000 : Int) * (106749844891573841 : Int) = (120429079647500000 : Int) * 200 * 106749844891573841 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G004082S) = N3.frac (120429079647500000) (106749844891573841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G004082S = (((229 : Rat) / 200) * q11LiteralS005G004082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G004082S = N3.frac (120429079647500000) (106749844891573841) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * 106749844891573841 = (120429079647500000 : Int) * 106749844891573841 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G004082S = q11EdgeS005G004082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G004082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G004082S = q11EdgeS005G004082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G004082S = N3.frac (105178235500000000) (106749844891573841) := by simp only [q11LiteralS005G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (105178235500000000 : Int) * (106749844891573841 : Int) = (-134449338439650000 : Int) * 10000 * 106749844891573841 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G004082S) = N3.frac (-134449338439650000) (106749844891573841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G004082Xp = N3.frac (-134449338439650000) (106749844891573841) := by simp only [q11EdgeS005G004082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-134449338439650000 : Int) * 106749844891573841 = (-134449338439650000 : Int) * 106749844891573841 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G004082S) = q11EdgeS005G004082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G004082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G004082C = q11EdgeS005G004082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G004082C = N3.frac (18250155108426159) (106749844891573841) := by simp only [q11LiteralS005G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (18250155108426159 : Int) * (21349968978314768200 : Int) = (4179285519829590411 : Int) * 200 * 106749844891573841 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G004082C) = N3.frac (4179285519829590411) (21349968978314768200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082Yp = N3.frac (4179285519829590411) (21349968978314768200) := by simp only [q11EdgeS005G004082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4179285519829590411 : Int) * 21349968978314768200 = (4179285519829590411 : Int) * 21349968978314768200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G004082C) = q11EdgeS005G004082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
