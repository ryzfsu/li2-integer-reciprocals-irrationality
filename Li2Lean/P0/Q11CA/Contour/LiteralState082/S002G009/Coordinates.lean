/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G009.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G009082X : Rat := ((751778123299096617361 : Rat) / 313977208394829445000)
def q11EdgeS002G009082Y : Rat := ((9840368732500000 : Rat) / 62795441678965889)
def q11EdgeS002G009082Xp : Rat := ((-10985976725550000 : Rat) / 62795441678965889)
def q11EdgeS002G009082Yp : Rat := ((14244843855516811419 : Rat) / 12559088335793177800)
theorem q11EdgeS002G009082X_exact : ellXq q11LiteralS002G009082C = q11EdgeS002G009082X := by
  have hBridge1 : q11LiteralS002G009082C = N3.frac (62204558321034111) (62795441678965889) := by simp only [q11LiteralS002G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (627954416789658890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62204558321034111 : Int) * (627954416789658890000 : Int) = (795160869017779040913 : Int) * 10000 * 62795441678965889 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G009082C) = N3.frac (795160869017779040913) (627954416789658890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (627954416789658890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (313977208394829445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 627954416789658890000 + (795160869017779040913 : Int) * 10000) * (313977208394829445000 : Int) = (751778123299096617361 : Int) * 10000 * 627954416789658890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G009082C)) = N3.frac (751778123299096617361) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G009082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G009082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G009082C = N3.frac (751778123299096617361) (313977208394829445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := by simp only [q11EdgeS002G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (313977208394829445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313977208394829445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751778123299096617361 : Int) * 313977208394829445000 = (751778123299096617361 : Int) * 313977208394829445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G009082C = q11EdgeS002G009082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G009082Y_exact : ellYq q11LiteralS002G009082S = q11EdgeS002G009082Y := by
  have hBridge1 : q11LiteralS002G009082S = N3.frac (8594208500000000) (62795441678965889) := by simp only [q11LiteralS002G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (8594208500000000 : Int) * (62795441678965889 : Int) = (9840368732500000 : Int) * 200 * 62795441678965889 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G009082S) = N3.frac (9840368732500000) (62795441678965889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G009082S = (((229 : Rat) / 200) * q11LiteralS002G009082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G009082S = N3.frac (9840368732500000) (62795441678965889) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := by simp only [q11EdgeS002G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9840368732500000 : Int) * 62795441678965889 = (9840368732500000 : Int) * 62795441678965889 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G009082S = q11EdgeS002G009082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G009082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G009082S = q11EdgeS002G009082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G009082S = N3.frac (8594208500000000) (62795441678965889) := by simp only [q11LiteralS002G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (8594208500000000 : Int) * (62795441678965889 : Int) = (-10985976725550000 : Int) * 10000 * 62795441678965889 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G009082S) = N3.frac (-10985976725550000) (62795441678965889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G009082Xp = N3.frac (-10985976725550000) (62795441678965889) := by simp only [q11EdgeS002G009082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10985976725550000 : Int) * 62795441678965889 = (-10985976725550000 : Int) * 62795441678965889 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G009082S) = q11EdgeS002G009082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G009082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G009082C = q11EdgeS002G009082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G009082C = N3.frac (62204558321034111) (62795441678965889) := by simp only [q11LiteralS002G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62795441678965889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12559088335793177800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62204558321034111 : Int) * (12559088335793177800 : Int) = (14244843855516811419 : Int) * 200 * 62795441678965889 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G009082C) = N3.frac (14244843855516811419) (12559088335793177800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082Yp = N3.frac (14244843855516811419) (12559088335793177800) := by simp only [q11EdgeS002G009082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12559088335793177800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12559088335793177800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14244843855516811419 : Int) * 12559088335793177800 = (14244843855516811419 : Int) * 12559088335793177800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G009082C) = q11EdgeS002G009082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
