/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G011082X : Rat := ((685703863691710129849 : Rat) / 753885727751597005000)
def q11EdgeS005G011082Y : Rat := ((170098166322500000 : Rat) / 150777145550319401)
def q11EdgeS005G011082Xp : Rat := ((-189900861144150000 : Rat) / 150777145550319401)
def q11EdgeS005G011082Yp : Rat := ((-5902966331023142829 : Rat) / 30155429110063880200)
theorem q11EdgeS005G011082X_exact : ellXq q11LiteralS005G011082C = q11EdgeS005G011082X := by
  have hBridge1 : q11LiteralS005G011082C = N3.frac (-25777145550319401) (150777145550319401) := by simp only [q11LiteralS005G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1507771455503194010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-25777145550319401 : Int) * (1507771455503194010000 : Int) = (-329509251569732902983 : Int) * 10000 * 150777145550319401 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G011082C) = N3.frac (-329509251569732902983) (1507771455503194010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1507771455503194010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 1507771455503194010000 + (-329509251569732902983 : Int) * 10000) * (753885727751597005000 : Int) = (685703863691710129849 : Int) * 10000 * 1507771455503194010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G011082C)) = N3.frac (685703863691710129849) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G011082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G011082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G011082C = N3.frac (685703863691710129849) (753885727751597005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (685703863691710129849 : Int) * 753885727751597005000 = (685703863691710129849 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G011082C = q11EdgeS005G011082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G011082Y_exact : ellYq q11LiteralS005G011082S = q11EdgeS005G011082Y := by
  have hBridge1 : q11LiteralS005G011082S = N3.frac (148557350500000000) (150777145550319401) := by simp only [q11LiteralS005G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (148557350500000000 : Int) * (150777145550319401 : Int) = (170098166322500000 : Int) * 200 * 150777145550319401 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G011082S) = N3.frac (170098166322500000) (150777145550319401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G011082S = (((229 : Rat) / 200) * q11LiteralS005G011082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G011082S = N3.frac (170098166322500000) (150777145550319401) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170098166322500000 : Int) * 150777145550319401 = (170098166322500000 : Int) * 150777145550319401 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G011082S = q11EdgeS005G011082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G011082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G011082S = q11EdgeS005G011082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G011082S = N3.frac (148557350500000000) (150777145550319401) := by simp only [q11LiteralS005G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (148557350500000000 : Int) * (150777145550319401 : Int) = (-189900861144150000 : Int) * 10000 * 150777145550319401 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G011082S) = N3.frac (-189900861144150000) (150777145550319401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G011082Xp = N3.frac (-189900861144150000) (150777145550319401) := by simp only [q11EdgeS005G011082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-189900861144150000 : Int) * 150777145550319401 = (-189900861144150000 : Int) * 150777145550319401 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G011082S) = q11EdgeS005G011082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G011082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G011082C = q11EdgeS005G011082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G011082C = N3.frac (-25777145550319401) (150777145550319401) := by simp only [q11LiteralS005G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-25777145550319401 : Int) * (30155429110063880200 : Int) = (-5902966331023142829 : Int) * 200 * 150777145550319401 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G011082C) = N3.frac (-5902966331023142829) (30155429110063880200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082Yp = N3.frac (-5902966331023142829) (30155429110063880200) := by simp only [q11EdgeS005G011082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-5902966331023142829 : Int) * 30155429110063880200 = (-5902966331023142829 : Int) * 30155429110063880200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G011082C) = q11EdgeS005G011082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
