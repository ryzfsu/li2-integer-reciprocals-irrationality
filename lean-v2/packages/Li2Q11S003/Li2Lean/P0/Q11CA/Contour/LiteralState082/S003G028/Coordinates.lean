/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G028.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G028082X : Rat := ((480342292776660667441 : Rat) / 206243057412379045000)
def q11EdgeS003G028082Y : Rat := ((16183749226000000 : Rat) / 41248611482475809)
def q11EdgeS003G028082Xp : Rat := ((-18067848590040000 : Rat) / 41248611482475809)
def q11EdgeS003G028082Yp : Rat := ((8874067970513039739 : Rat) / 8249722296495161800)
theorem q11EdgeS003G028082X_exact : ellXq q11LiteralS003G028082C = q11EdgeS003G028082X := by
  have hBridge1 : q11LiteralS003G028082C = N3.frac (38751388517524191) (41248611482475809) := by simp only [q11LiteralS003G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (412486114824758090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (38751388517524191 : Int) * (412486114824758090000 : Int) = (495358999419511733553 : Int) * 10000 * 41248611482475809 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G028082C) = N3.frac (495358999419511733553) (412486114824758090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (412486114824758090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (206243057412379045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 412486114824758090000 + (495358999419511733553 : Int) * 10000) * (206243057412379045000 : Int) = (480342292776660667441 : Int) * 10000 * 412486114824758090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G028082C)) = N3.frac (480342292776660667441) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G028082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G028082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G028082C = N3.frac (480342292776660667441) (206243057412379045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := by simp only [q11EdgeS003G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (206243057412379045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (206243057412379045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (480342292776660667441 : Int) * 206243057412379045000 = (480342292776660667441 : Int) * 206243057412379045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G028082C = q11EdgeS003G028082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G028082Y_exact : ellYq q11LiteralS003G028082S = q11EdgeS003G028082Y := by
  have hBridge1 : q11LiteralS003G028082S = N3.frac (14134278800000000) (41248611482475809) := by simp only [q11LiteralS003G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (14134278800000000 : Int) * (41248611482475809 : Int) = (16183749226000000 : Int) * 200 * 41248611482475809 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G028082S) = N3.frac (16183749226000000) (41248611482475809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G028082S = (((229 : Rat) / 200) * q11LiteralS003G028082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G028082S = N3.frac (16183749226000000) (41248611482475809) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := by simp only [q11EdgeS003G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16183749226000000 : Int) * 41248611482475809 = (16183749226000000 : Int) * 41248611482475809 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G028082S = q11EdgeS003G028082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G028082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G028082S = q11EdgeS003G028082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G028082S = N3.frac (14134278800000000) (41248611482475809) := by simp only [q11LiteralS003G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (14134278800000000 : Int) * (41248611482475809 : Int) = (-18067848590040000 : Int) * 10000 * 41248611482475809 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G028082S) = N3.frac (-18067848590040000) (41248611482475809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G028082Xp = N3.frac (-18067848590040000) (41248611482475809) := by simp only [q11EdgeS003G028082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-18067848590040000 : Int) * 41248611482475809 = (-18067848590040000 : Int) * 41248611482475809 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G028082S) = q11EdgeS003G028082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G028082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G028082C = q11EdgeS003G028082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G028082C = N3.frac (38751388517524191) (41248611482475809) := by simp only [q11LiteralS003G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (41248611482475809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8249722296495161800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (38751388517524191 : Int) * (8249722296495161800 : Int) = (8874067970513039739 : Int) * 200 * 41248611482475809 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G028082C) = N3.frac (8874067970513039739) (8249722296495161800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082Yp = N3.frac (8874067970513039739) (8249722296495161800) := by simp only [q11EdgeS003G028082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8249722296495161800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8249722296495161800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8874067970513039739 : Int) * 8249722296495161800 = (8874067970513039739 : Int) * 8249722296495161800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G028082C) = q11EdgeS003G028082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
