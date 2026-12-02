/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G014.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G014082X : Rat := ((480856967437222473289 : Rat) / 202816461802779805000)
def q11EdgeS003G014082Y : Rat := ((10870071698000000 : Rat) / 40563292360555961)
def q11EdgeS003G014082Xp : Rat := ((-12135556900920000 : Rat) / 40563292360555961)
def q11EdgeS003G014082Yp : Rat := ((9031006049432684931 : Rat) / 8112658472111192200)
theorem q11EdgeS003G014082X_exact : ellXq q11LiteralS003G014082C = q11EdgeS003G014082X := by
  have hBridge1 : q11LiteralS003G014082C = N3.frac (39436707639444039) (40563292360555961) := by simp only [q11LiteralS003G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (405632923605559610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (39436707639444039 : Int) * (405632923605559610000 : Int) = (504119433755013150537 : Int) * 10000 * 40563292360555961 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G014082C) = N3.frac (504119433755013150537) (405632923605559610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (405632923605559610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (202816461802779805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 405632923605559610000 + (504119433755013150537 : Int) * 10000) * (202816461802779805000 : Int) = (480856967437222473289 : Int) * 10000 * 405632923605559610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G014082C)) = N3.frac (480856967437222473289) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G014082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G014082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G014082C = N3.frac (480856967437222473289) (202816461802779805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := by simp only [q11EdgeS003G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (202816461802779805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (202816461802779805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (480856967437222473289 : Int) * 202816461802779805000 = (480856967437222473289 : Int) * 202816461802779805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G014082C = q11EdgeS003G014082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G014082Y_exact : ellYq q11LiteralS003G014082S = q11EdgeS003G014082Y := by
  have hBridge1 : q11LiteralS003G014082S = N3.frac (9493512400000000) (40563292360555961) := by simp only [q11LiteralS003G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (9493512400000000 : Int) * (40563292360555961 : Int) = (10870071698000000 : Int) * 200 * 40563292360555961 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G014082S) = N3.frac (10870071698000000) (40563292360555961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G014082S = (((229 : Rat) / 200) * q11LiteralS003G014082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G014082S = N3.frac (10870071698000000) (40563292360555961) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := by simp only [q11EdgeS003G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10870071698000000 : Int) * 40563292360555961 = (10870071698000000 : Int) * 40563292360555961 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G014082S = q11EdgeS003G014082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G014082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G014082S = q11EdgeS003G014082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G014082S = N3.frac (9493512400000000) (40563292360555961) := by simp only [q11LiteralS003G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (9493512400000000 : Int) * (40563292360555961 : Int) = (-12135556900920000 : Int) * 10000 * 40563292360555961 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G014082S) = N3.frac (-12135556900920000) (40563292360555961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G014082Xp = N3.frac (-12135556900920000) (40563292360555961) := by simp only [q11EdgeS003G014082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12135556900920000 : Int) * 40563292360555961 = (-12135556900920000 : Int) * 40563292360555961 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G014082S) = q11EdgeS003G014082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G014082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G014082C = q11EdgeS003G014082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G014082C = N3.frac (39436707639444039) (40563292360555961) := by simp only [q11LiteralS003G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40563292360555961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8112658472111192200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39436707639444039 : Int) * (8112658472111192200 : Int) = (9031006049432684931 : Int) * 200 * 40563292360555961 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G014082C) = N3.frac (9031006049432684931) (8112658472111192200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082Yp = N3.frac (9031006049432684931) (8112658472111192200) := by simp only [q11EdgeS003G014082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8112658472111192200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8112658472111192200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9031006049432684931 : Int) * 8112658472111192200 = (9031006049432684931 : Int) * 8112658472111192200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G014082C) = q11EdgeS003G014082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
