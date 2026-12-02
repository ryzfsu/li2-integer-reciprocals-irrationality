/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G031.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G031082X : Rat := ((12031561459299896169049 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082Y : Rat := ((55337618710000000 : Rat) / 1000583942343680201)
def q11EdgeS000G031082Xp : Rat := ((-61779980783400000 : Rat) / 1000583942343680201)
def q11EdgeS000G031082Yp : Rat := ((228866277203297233971 : Rat) / 200116788468736040200)
theorem q11EdgeS000G031082X_exact : ellXq q11LiteralS000G031082C = q11EdgeS000G031082X := by
  have hBridge1 : q11LiteralS000G031082C = N3.frac (999416057656319799) (1000583942343680201) := by simp only [q11LiteralS000G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10005839423436802010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (999416057656319799 : Int) * (10005839423436802010000 : Int) = (12775535465020735990617 : Int) * 10000 * 1000583942343680201 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G031082C) = N3.frac (12775535465020735990617) (10005839423436802010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10005839423436802010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5002919711718401005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10005839423436802010000 + (12775535465020735990617 : Int) * 10000) * (5002919711718401005000 : Int) = (12031561459299896169049 : Int) * 10000 * 10005839423436802010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G031082C)) = N3.frac (12031561459299896169049) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G031082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G031082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G031082C = N3.frac (12031561459299896169049) (5002919711718401005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := by simp only [q11EdgeS000G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5002919711718401005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5002919711718401005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12031561459299896169049 : Int) * 5002919711718401005000 = (12031561459299896169049 : Int) * 5002919711718401005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G031082C = q11EdgeS000G031082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G031082Y_exact : ellYq q11LiteralS000G031082S = q11EdgeS000G031082Y := by
  have hBridge1 : q11LiteralS000G031082S = N3.frac (48329798000000000) (1000583942343680201) := by simp only [q11LiteralS000G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (48329798000000000 : Int) * (1000583942343680201 : Int) = (55337618710000000 : Int) * 200 * 1000583942343680201 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G031082S) = N3.frac (55337618710000000) (1000583942343680201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G031082S = (((229 : Rat) / 200) * q11LiteralS000G031082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G031082S = N3.frac (55337618710000000) (1000583942343680201) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := by simp only [q11EdgeS000G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55337618710000000 : Int) * 1000583942343680201 = (55337618710000000 : Int) * 1000583942343680201 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G031082S = q11EdgeS000G031082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G031082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G031082S = q11EdgeS000G031082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G031082S = N3.frac (48329798000000000) (1000583942343680201) := by simp only [q11LiteralS000G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (48329798000000000 : Int) * (1000583942343680201 : Int) = (-61779980783400000 : Int) * 10000 * 1000583942343680201 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G031082S) = N3.frac (-61779980783400000) (1000583942343680201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G031082Xp = N3.frac (-61779980783400000) (1000583942343680201) := by simp only [q11EdgeS000G031082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-61779980783400000 : Int) * 1000583942343680201 = (-61779980783400000 : Int) * 1000583942343680201 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G031082S) = q11EdgeS000G031082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G031082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G031082C = q11EdgeS000G031082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G031082C = N3.frac (999416057656319799) (1000583942343680201) := by simp only [q11LiteralS000G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200116788468736040200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (999416057656319799 : Int) * (200116788468736040200 : Int) = (228866277203297233971 : Int) * 200 * 1000583942343680201 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G031082C) = N3.frac (228866277203297233971) (200116788468736040200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082Yp = N3.frac (228866277203297233971) (200116788468736040200) := by simp only [q11EdgeS000G031082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200116788468736040200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200116788468736040200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228866277203297233971 : Int) * 200116788468736040200 = (228866277203297233971 : Int) * 200116788468736040200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G031082C) = q11EdgeS000G031082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
