/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G032.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G032082X : Rat := ((3000331183205432998681 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082Y : Rat := ((115704353365000000 : Rat) / 260211473761074569)
def q11EdgeS003G032082Xp : Rat := ((-129174563237100000 : Rat) / 260211473761074569)
def q11EdgeS003G032082Yp : Rat := ((54911572508713923699 : Rat) / 52042294752214913800)
theorem q11EdgeS003G032082X_exact : ellXq q11LiteralS003G032082C = q11EdgeS003G032082X := by
  have hBridge1 : q11LiteralS003G032082C = N3.frac (239788526238925431) (260211473761074569) := by simp only [q11LiteralS003G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2602114737610745690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (239788526238925431 : Int) * (2602114737610745690000 : Int) = (3065216730912183784473 : Int) * 10000 * 260211473761074569 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G032082C) = N3.frac (3065216730912183784473) (2602114737610745690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2602114737610745690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1301057368805372845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2602114737610745690000 + (3065216730912183784473 : Int) * 10000) * (1301057368805372845000 : Int) = (3000331183205432998681 : Int) * 10000 * 2602114737610745690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G032082C)) = N3.frac (3000331183205432998681) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G032082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G032082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G032082C = N3.frac (3000331183205432998681) (1301057368805372845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := by simp only [q11EdgeS003G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1301057368805372845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1301057368805372845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3000331183205432998681 : Int) * 1301057368805372845000 = (3000331183205432998681 : Int) * 1301057368805372845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G032082C = q11EdgeS003G032082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G032082Y_exact : ellYq q11LiteralS003G032082S = q11EdgeS003G032082Y := by
  have hBridge1 : q11LiteralS003G032082S = N3.frac (101051837000000000) (260211473761074569) := by simp only [q11LiteralS003G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (101051837000000000 : Int) * (260211473761074569 : Int) = (115704353365000000 : Int) * 200 * 260211473761074569 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G032082S) = N3.frac (115704353365000000) (260211473761074569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G032082S = (((229 : Rat) / 200) * q11LiteralS003G032082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G032082S = N3.frac (115704353365000000) (260211473761074569) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := by simp only [q11EdgeS003G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (115704353365000000 : Int) * 260211473761074569 = (115704353365000000 : Int) * 260211473761074569 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G032082S = q11EdgeS003G032082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G032082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G032082S = q11EdgeS003G032082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G032082S = N3.frac (101051837000000000) (260211473761074569) := by simp only [q11LiteralS003G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (101051837000000000 : Int) * (260211473761074569 : Int) = (-129174563237100000 : Int) * 10000 * 260211473761074569 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G032082S) = N3.frac (-129174563237100000) (260211473761074569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G032082Xp = N3.frac (-129174563237100000) (260211473761074569) := by simp only [q11EdgeS003G032082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-129174563237100000 : Int) * 260211473761074569 = (-129174563237100000 : Int) * 260211473761074569 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G032082S) = q11EdgeS003G032082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G032082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G032082C = q11EdgeS003G032082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G032082C = N3.frac (239788526238925431) (260211473761074569) := by simp only [q11LiteralS003G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (260211473761074569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52042294752214913800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (239788526238925431 : Int) * (52042294752214913800 : Int) = (54911572508713923699 : Int) * 200 * 260211473761074569 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G032082C) = N3.frac (54911572508713923699) (52042294752214913800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082Yp = N3.frac (54911572508713923699) (52042294752214913800) := by simp only [q11EdgeS003G032082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (52042294752214913800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (52042294752214913800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (54911572508713923699 : Int) * 52042294752214913800 = (54911572508713923699 : Int) * 52042294752214913800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G032082C) = q11EdgeS003G032082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
