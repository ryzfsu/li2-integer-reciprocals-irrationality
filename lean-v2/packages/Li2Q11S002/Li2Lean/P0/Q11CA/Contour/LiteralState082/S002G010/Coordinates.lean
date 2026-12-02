/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G010.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G010082X : Rat := ((19245391908069126521 : Rat) / 8038669054133645000)
def q11EdgeS002G010082Y : Rat := ((254737126800000 : Rat) / 1607733810826729)
def q11EdgeS002G010082Xp : Rat := ((-284393422872000 : Rat) / 1607733810826729)
def q11EdgeS002G010082Yp : Rat := ((364628957320679059 : Rat) / 321546762165345800)
theorem q11EdgeS002G010082X_exact : ellXq q11LiteralS002G010082C = q11EdgeS002G010082X := by
  have hBridge1 : q11LiteralS002G010082C = N3.frac (1592266189173271) (1607733810826729) := by simp only [q11LiteralS002G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16077338108267290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (1592266189173271 : Int) * (16077338108267290000 : Int) = (20353938696201923193 : Int) * 10000 * 1607733810826729 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G010082C) = N3.frac (20353938696201923193) (16077338108267290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16077338108267290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8038669054133645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 16077338108267290000 + (20353938696201923193 : Int) * 10000) * (8038669054133645000 : Int) = (19245391908069126521 : Int) * 10000 * 16077338108267290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G010082C)) = N3.frac (19245391908069126521) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G010082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G010082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G010082C = N3.frac (19245391908069126521) (8038669054133645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := by simp only [q11EdgeS002G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (8038669054133645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8038669054133645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19245391908069126521 : Int) * 8038669054133645000 = (19245391908069126521 : Int) * 8038669054133645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G010082C = q11EdgeS002G010082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G010082Y_exact : ellYq q11LiteralS002G010082S = q11EdgeS002G010082Y := by
  have hBridge1 : q11LiteralS002G010082S = N3.frac (222477840000000) (1607733810826729) := by simp only [q11LiteralS002G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (222477840000000 : Int) * (1607733810826729 : Int) = (254737126800000 : Int) * 200 * 1607733810826729 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G010082S) = N3.frac (254737126800000) (1607733810826729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G010082S = (((229 : Rat) / 200) * q11LiteralS002G010082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G010082S = N3.frac (254737126800000) (1607733810826729) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := by simp only [q11EdgeS002G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (254737126800000 : Int) * 1607733810826729 = (254737126800000 : Int) * 1607733810826729 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G010082S = q11EdgeS002G010082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G010082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G010082S = q11EdgeS002G010082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G010082S = N3.frac (222477840000000) (1607733810826729) := by simp only [q11LiteralS002G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (222477840000000 : Int) * (1607733810826729 : Int) = (-284393422872000 : Int) * 10000 * 1607733810826729 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G010082S) = N3.frac (-284393422872000) (1607733810826729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G010082Xp = N3.frac (-284393422872000) (1607733810826729) := by simp only [q11EdgeS002G010082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-284393422872000 : Int) * 1607733810826729 = (-284393422872000 : Int) * 1607733810826729 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G010082S) = q11EdgeS002G010082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G010082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G010082C = q11EdgeS002G010082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G010082C = N3.frac (1592266189173271) (1607733810826729) := by simp only [q11LiteralS002G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1607733810826729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321546762165345800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1592266189173271 : Int) * (321546762165345800 : Int) = (364628957320679059 : Int) * 200 * 1607733810826729 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G010082C) = N3.frac (364628957320679059) (321546762165345800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082Yp = N3.frac (364628957320679059) (321546762165345800) := by simp only [q11EdgeS002G010082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (321546762165345800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (321546762165345800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (364628957320679059 : Int) * 321546762165345800 = (364628957320679059 : Int) * 321546762165345800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G010082C) = q11EdgeS002G010082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
