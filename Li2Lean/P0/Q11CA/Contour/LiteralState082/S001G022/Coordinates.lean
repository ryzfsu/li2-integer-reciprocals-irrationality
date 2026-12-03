/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G022.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G022082X : Rat := ((751891974691503184681 : Rat) / 313219209776942845000)
def q11EdgeS001G022082Y : Rat := ((6866228942500000 : Rat) / 62643841955388569)
def q11EdgeS001G022082Xp : Rat := ((-7665589918950000 : Rat) / 62643841955388569)
def q11EdgeS001G022082Yp : Rat := ((14279560192216017699 : Rat) / 12528768391077713800)
theorem q11EdgeS001G022082X_exact : ellXq q11LiteralS001G022082C = q11EdgeS001G022082X := by
  have hBridge1 : q11LiteralS001G022082C = N3.frac (62356158044611431) (62643841955388569) := by simp only [q11LiteralS001G022082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (626438419553885690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62356158044611431 : Int) * (626438419553885690000 : Int) = (797098768284267922473 : Int) * 10000 * 62643841955388569 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G022082C) = N3.frac (797098768284267922473) (626438419553885690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (626438419553885690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (313219209776942845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 626438419553885690000 + (797098768284267922473 : Int) * 10000) * (313219209776942845000 : Int) = (751891974691503184681 : Int) * 10000 * 626438419553885690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G022082C)) = N3.frac (751891974691503184681) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G022082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G022082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G022082C = N3.frac (751891974691503184681) (313219209776942845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := by simp only [q11EdgeS001G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (313219209776942845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313219209776942845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751891974691503184681 : Int) * 313219209776942845000 = (751891974691503184681 : Int) * 313219209776942845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G022082C = q11EdgeS001G022082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G022082Y_exact : ellYq q11LiteralS001G022082S = q11EdgeS001G022082Y := by
  have hBridge1 : q11LiteralS001G022082S = N3.frac (5996706500000000) (62643841955388569) := by simp only [q11LiteralS001G022082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (5996706500000000 : Int) * (62643841955388569 : Int) = (6866228942500000 : Int) * 200 * 62643841955388569 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G022082S) = N3.frac (6866228942500000) (62643841955388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G022082S = (((229 : Rat) / 200) * q11LiteralS001G022082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G022082S = N3.frac (6866228942500000) (62643841955388569) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := by simp only [q11EdgeS001G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6866228942500000 : Int) * 62643841955388569 = (6866228942500000 : Int) * 62643841955388569 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G022082S = q11EdgeS001G022082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G022082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G022082S = q11EdgeS001G022082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G022082S = N3.frac (5996706500000000) (62643841955388569) := by simp only [q11LiteralS001G022082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (5996706500000000 : Int) * (62643841955388569 : Int) = (-7665589918950000 : Int) * 10000 * 62643841955388569 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G022082S) = N3.frac (-7665589918950000) (62643841955388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G022082Xp = N3.frac (-7665589918950000) (62643841955388569) := by simp only [q11EdgeS001G022082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-7665589918950000 : Int) * 62643841955388569 = (-7665589918950000 : Int) * 62643841955388569 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G022082S) = q11EdgeS001G022082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G022082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G022082C = q11EdgeS001G022082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G022082C = N3.frac (62356158044611431) (62643841955388569) := by simp only [q11LiteralS001G022082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62643841955388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12528768391077713800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62356158044611431 : Int) * (12528768391077713800 : Int) = (14279560192216017699 : Int) * 200 * 62643841955388569 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G022082C) = N3.frac (14279560192216017699) (12528768391077713800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082Yp = N3.frac (14279560192216017699) (12528768391077713800) := by simp only [q11EdgeS001G022082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12528768391077713800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12528768391077713800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14279560192216017699 : Int) * 12528768391077713800 = (14279560192216017699 : Int) * 12528768391077713800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G022082C) = q11EdgeS001G022082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
