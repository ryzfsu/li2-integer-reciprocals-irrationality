/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G037.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G037082X : Rat := ((12025867303023837344449 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082Y : Rat := ((206938485790000000 : Rat) / 1008166041246554801)
def q11EdgeS002G037082Xp : Rat := ((-231030101646600000 : Rat) / 1008166041246554801)
def q11EdgeS002G037082Yp : Rat := ((227129976554538950571 : Rat) / 201633208249310960200)
theorem q11EdgeS002G037082X_exact : ellXq q11LiteralS002G037082C = q11EdgeS002G037082X := by
  have hBridge1 : q11LiteralS002G037082C = N3.frac (991833958753445199) (1008166041246554801) := by simp only [q11LiteralS002G037082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10081660412465548010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (991833958753445199 : Int) * (10081660412465548010000 : Int) = (12678613494745289978817 : Int) * 10000 * 1008166041246554801 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G037082C) = N3.frac (12678613494745289978817) (10081660412465548010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10081660412465548010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5040830206232774005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10081660412465548010000 + (12678613494745289978817 : Int) * 10000) * (5040830206232774005000 : Int) = (12025867303023837344449 : Int) * 10000 * 10081660412465548010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G037082C)) = N3.frac (12025867303023837344449) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G037082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G037082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G037082C = N3.frac (12025867303023837344449) (5040830206232774005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := by simp only [q11EdgeS002G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5040830206232774005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5040830206232774005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12025867303023837344449 : Int) * 5040830206232774005000 = (12025867303023837344449 : Int) * 5040830206232774005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G037082C = q11EdgeS002G037082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G037082Y_exact : ellYq q11LiteralS002G037082S = q11EdgeS002G037082Y := by
  have hBridge1 : q11LiteralS002G037082S = N3.frac (180732302000000000) (1008166041246554801) := by simp only [q11LiteralS002G037082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (180732302000000000 : Int) * (1008166041246554801 : Int) = (206938485790000000 : Int) * 200 * 1008166041246554801 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G037082S) = N3.frac (206938485790000000) (1008166041246554801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G037082S = (((229 : Rat) / 200) * q11LiteralS002G037082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G037082S = N3.frac (206938485790000000) (1008166041246554801) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := by simp only [q11EdgeS002G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (206938485790000000 : Int) * 1008166041246554801 = (206938485790000000 : Int) * 1008166041246554801 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G037082S = q11EdgeS002G037082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G037082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G037082S = q11EdgeS002G037082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G037082S = N3.frac (180732302000000000) (1008166041246554801) := by simp only [q11LiteralS002G037082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (180732302000000000 : Int) * (1008166041246554801 : Int) = (-231030101646600000 : Int) * 10000 * 1008166041246554801 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G037082S) = N3.frac (-231030101646600000) (1008166041246554801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G037082Xp = N3.frac (-231030101646600000) (1008166041246554801) := by simp only [q11EdgeS002G037082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-231030101646600000 : Int) * 1008166041246554801 = (-231030101646600000 : Int) * 1008166041246554801 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G037082S) = q11EdgeS002G037082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G037082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G037082C = q11EdgeS002G037082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G037082C = N3.frac (991833958753445199) (1008166041246554801) := by simp only [q11LiteralS002G037082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201633208249310960200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (991833958753445199 : Int) * (201633208249310960200 : Int) = (227129976554538950571 : Int) * 200 * 1008166041246554801 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G037082C) = N3.frac (227129976554538950571) (201633208249310960200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082Yp = N3.frac (227129976554538950571) (201633208249310960200) := by simp only [q11EdgeS002G037082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201633208249310960200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201633208249310960200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227129976554538950571 : Int) * 201633208249310960200 = (227129976554538950571 : Int) * 201633208249310960200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G037082C) = q11EdgeS002G037082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
