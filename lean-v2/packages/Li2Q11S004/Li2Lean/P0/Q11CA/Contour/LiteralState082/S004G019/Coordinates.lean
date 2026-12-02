/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G019.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G019082X : Rat := ((476891340679392757849 : Rat) / 229218770443457005000)
def q11EdgeS004G019082Y : Rat := ((35011558558000000 : Rat) / 45843754088691401)
def q11EdgeS004G019082Xp : Rat := ((-39087576685320000 : Rat) / 45843754088691401)
def q11EdgeS004G019082Yp : Rat := ((7821780313689669171 : Rat) / 9168750817738280200)
theorem q11EdgeS004G019082X_exact : ellXq q11LiteralS004G019082C = q11EdgeS004G019082X := by
  have hBridge1 : q11LiteralS004G019082C = N3.frac (34156245911308599) (45843754088691401) := by simp only [q11LiteralS004G019082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (458437540886914010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (34156245911308599 : Int) * (458437540886914010000 : Int) = (436619291484257821017 : Int) * 10000 * 45843754088691401 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G019082C) = N3.frac (436619291484257821017) (458437540886914010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (458437540886914010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (229218770443457005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 458437540886914010000 + (436619291484257821017 : Int) * 10000) * (229218770443457005000 : Int) = (476891340679392757849 : Int) * 10000 * 458437540886914010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G019082C)) = N3.frac (476891340679392757849) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G019082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G019082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G019082C = N3.frac (476891340679392757849) (229218770443457005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := by simp only [q11EdgeS004G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (229218770443457005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (229218770443457005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (476891340679392757849 : Int) * 229218770443457005000 = (476891340679392757849 : Int) * 229218770443457005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G019082C = q11EdgeS004G019082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G019082Y_exact : ellYq q11LiteralS004G019082S = q11EdgeS004G019082Y := by
  have hBridge1 : q11LiteralS004G019082S = N3.frac (30577780400000000) (45843754088691401) := by simp only [q11LiteralS004G019082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (30577780400000000 : Int) * (45843754088691401 : Int) = (35011558558000000 : Int) * 200 * 45843754088691401 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G019082S) = N3.frac (35011558558000000) (45843754088691401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G019082S = (((229 : Rat) / 200) * q11LiteralS004G019082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G019082S = N3.frac (35011558558000000) (45843754088691401) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := by simp only [q11EdgeS004G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35011558558000000 : Int) * 45843754088691401 = (35011558558000000 : Int) * 45843754088691401 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G019082S = q11EdgeS004G019082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G019082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G019082S = q11EdgeS004G019082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G019082S = N3.frac (30577780400000000) (45843754088691401) := by simp only [q11LiteralS004G019082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (30577780400000000 : Int) * (45843754088691401 : Int) = (-39087576685320000 : Int) * 10000 * 45843754088691401 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G019082S) = N3.frac (-39087576685320000) (45843754088691401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G019082Xp = N3.frac (-39087576685320000) (45843754088691401) := by simp only [q11EdgeS004G019082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-39087576685320000 : Int) * 45843754088691401 = (-39087576685320000 : Int) * 45843754088691401 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G019082S) = q11EdgeS004G019082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G019082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G019082C = q11EdgeS004G019082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G019082C = N3.frac (34156245911308599) (45843754088691401) := by simp only [q11LiteralS004G019082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45843754088691401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9168750817738280200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (34156245911308599 : Int) * (9168750817738280200 : Int) = (7821780313689669171 : Int) * 200 * 45843754088691401 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G019082C) = N3.frac (7821780313689669171) (9168750817738280200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082Yp = N3.frac (7821780313689669171) (9168750817738280200) := by simp only [q11EdgeS004G019082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9168750817738280200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9168750817738280200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7821780313689669171 : Int) * 9168750817738280200 = (7821780313689669171 : Int) * 9168750817738280200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G019082C) = q11EdgeS004G019082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
