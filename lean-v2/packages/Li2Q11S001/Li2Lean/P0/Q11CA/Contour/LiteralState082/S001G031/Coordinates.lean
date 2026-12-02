/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G031.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G031082X : Rat := ((481189476109031650409 : Rat) / 200602689021094205000)
def q11EdgeS001G031082Y : Rat := ((5028368718000000 : Rat) / 40120537804218841)
def q11EdgeS001G031082Xp : Rat := ((-5613767451720000 : Rat) / 40120537804218841)
def q11EdgeS001G031082Yp : Rat := ((9132396842833885411 : Rat) / 8024107560843768200)
theorem q11EdgeS001G031082X_exact : ellXq q11LiteralS001G031082C = q11EdgeS001G031082X := by
  have hBridge1 : q11LiteralS001G031082C = N3.frac (39879462195781159) (40120537804218841) := by simp only [q11LiteralS001G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (401205378042188410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (39879462195781159 : Int) * (401205378042188410000 : Int) = (509779165248670555497 : Int) * 10000 * 40120537804218841 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G031082C) = N3.frac (509779165248670555497) (401205378042188410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (401205378042188410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200602689021094205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 401205378042188410000 + (509779165248670555497 : Int) * 10000) * (200602689021094205000 : Int) = (481189476109031650409 : Int) * 10000 * 401205378042188410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G031082C)) = N3.frac (481189476109031650409) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G031082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G031082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G031082C = N3.frac (481189476109031650409) (200602689021094205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := by simp only [q11EdgeS001G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (200602689021094205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200602689021094205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481189476109031650409 : Int) * 200602689021094205000 = (481189476109031650409 : Int) * 200602689021094205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G031082C = q11EdgeS001G031082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G031082Y_exact : ellYq q11LiteralS001G031082S = q11EdgeS001G031082Y := by
  have hBridge1 : q11LiteralS001G031082S = N3.frac (4391588400000000) (40120537804218841) := by simp only [q11LiteralS001G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4391588400000000 : Int) * (40120537804218841 : Int) = (5028368718000000 : Int) * 200 * 40120537804218841 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G031082S) = N3.frac (5028368718000000) (40120537804218841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G031082S = (((229 : Rat) / 200) * q11LiteralS001G031082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G031082S = N3.frac (5028368718000000) (40120537804218841) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := by simp only [q11EdgeS001G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5028368718000000 : Int) * 40120537804218841 = (5028368718000000 : Int) * 40120537804218841 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G031082S = q11EdgeS001G031082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G031082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G031082S = q11EdgeS001G031082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G031082S = N3.frac (4391588400000000) (40120537804218841) := by simp only [q11LiteralS001G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4391588400000000 : Int) * (40120537804218841 : Int) = (-5613767451720000 : Int) * 10000 * 40120537804218841 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G031082S) = N3.frac (-5613767451720000) (40120537804218841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G031082Xp = N3.frac (-5613767451720000) (40120537804218841) := by simp only [q11EdgeS001G031082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5613767451720000 : Int) * 40120537804218841 = (-5613767451720000 : Int) * 40120537804218841 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G031082S) = q11EdgeS001G031082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G031082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G031082C = q11EdgeS001G031082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G031082C = N3.frac (39879462195781159) (40120537804218841) := by simp only [q11LiteralS001G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40120537804218841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8024107560843768200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39879462195781159 : Int) * (8024107560843768200 : Int) = (9132396842833885411 : Int) * 200 * 40120537804218841 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G031082C) = N3.frac (9132396842833885411) (8024107560843768200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082Yp = N3.frac (9132396842833885411) (8024107560843768200) := by simp only [q11EdgeS001G031082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8024107560843768200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8024107560843768200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9132396842833885411 : Int) * 8024107560843768200 = (9132396842833885411 : Int) * 8024107560843768200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G031082C) = q11EdgeS001G031082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
