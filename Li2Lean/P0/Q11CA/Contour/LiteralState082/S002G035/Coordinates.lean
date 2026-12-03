/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G035.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G035082X : Rat := ((12026075385784877162801 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082Y : Rat := ((203397472530000000 : Rat) / 1007888966997500449)
def q11EdgeS002G035082Xp : Rat := ((-227076846406200000 : Rat) / 1007888966997500449)
def q11EdgeS002G035082Yp : Rat := ((227193426557572397179 : Rat) / 201577793399500089800)
theorem q11EdgeS002G035082X_exact : ellXq q11LiteralS002G035082C = q11EdgeS002G035082X := by
  have hBridge1 : q11LiteralS002G035082C = N3.frac (992111033002499551) (1007888966997500449) := by simp only [q11LiteralS002G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10078889669975004490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (992111033002499551 : Int) * (10078889669975004490000 : Int) = (12682155334870951760433 : Int) * 10000 * 1007888966997500449 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G035082C) = N3.frac (12682155334870951760433) (10078889669975004490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10078889669975004490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5039444834987502245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10078889669975004490000 + (12682155334870951760433 : Int) * 10000) * (5039444834987502245000 : Int) = (12026075385784877162801 : Int) * 10000 * 10078889669975004490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G035082C)) = N3.frac (12026075385784877162801) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G035082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G035082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G035082C = N3.frac (12026075385784877162801) (5039444834987502245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := by simp only [q11EdgeS002G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5039444834987502245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5039444834987502245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12026075385784877162801 : Int) * 5039444834987502245000 = (12026075385784877162801 : Int) * 5039444834987502245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G035082C = q11EdgeS002G035082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G035082Y_exact : ellYq q11LiteralS002G035082S = q11EdgeS002G035082Y := by
  have hBridge1 : q11LiteralS002G035082S = N3.frac (177639714000000000) (1007888966997500449) := by simp only [q11LiteralS002G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (177639714000000000 : Int) * (1007888966997500449 : Int) = (203397472530000000 : Int) * 200 * 1007888966997500449 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G035082S) = N3.frac (203397472530000000) (1007888966997500449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G035082S = (((229 : Rat) / 200) * q11LiteralS002G035082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G035082S = N3.frac (203397472530000000) (1007888966997500449) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := by simp only [q11EdgeS002G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (203397472530000000 : Int) * 1007888966997500449 = (203397472530000000 : Int) * 1007888966997500449 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G035082S = q11EdgeS002G035082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G035082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G035082S = q11EdgeS002G035082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G035082S = N3.frac (177639714000000000) (1007888966997500449) := by simp only [q11LiteralS002G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (177639714000000000 : Int) * (1007888966997500449 : Int) = (-227076846406200000 : Int) * 10000 * 1007888966997500449 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G035082S) = N3.frac (-227076846406200000) (1007888966997500449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G035082Xp = N3.frac (-227076846406200000) (1007888966997500449) := by simp only [q11EdgeS002G035082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-227076846406200000 : Int) * 1007888966997500449 = (-227076846406200000 : Int) * 1007888966997500449 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G035082S) = q11EdgeS002G035082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G035082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G035082C = q11EdgeS002G035082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G035082C = N3.frac (992111033002499551) (1007888966997500449) := by simp only [q11LiteralS002G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201577793399500089800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (992111033002499551 : Int) * (201577793399500089800 : Int) = (227193426557572397179 : Int) * 200 * 1007888966997500449 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G035082C) = N3.frac (227193426557572397179) (201577793399500089800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082Yp = N3.frac (227193426557572397179) (201577793399500089800) := by simp only [q11EdgeS002G035082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201577793399500089800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201577793399500089800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227193426557572397179 : Int) * 201577793399500089800 = (227193426557572397179 : Int) * 201577793399500089800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G035082C) = q11EdgeS002G035082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
