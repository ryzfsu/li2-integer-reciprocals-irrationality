/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G000.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G000082X : Rat := ((479345753553444373081 : Rat) / 212877805902500845000)
def q11EdgeS004G000082Y : Rat := ((23243494046000000 : Rat) / 42575561180500169)
def q11EdgeS004G000082Xp : Rat := ((-25949483352840000 : Rat) / 42575561180500169)
def q11EdgeS004G000082Yp : Rat := ((8570196489665461299 : Rat) / 8515112236100033800)
theorem q11EdgeS004G000082X_exact : ellXq q11LiteralS004G000082C = q11EdgeS004G000082X := by
  have hBridge1 : q11LiteralS004G000082C = N3.frac (37424438819499831) (42575561180500169) := by simp only [q11LiteralS004G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (425755611805001690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (37424438819499831 : Int) * (425755611805001690000 : Int) = (478396601429666339673 : Int) * 10000 * 42575561180500169 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G000082C) = N3.frac (478396601429666339673) (425755611805001690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (425755611805001690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (212877805902500845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 425755611805001690000 + (478396601429666339673 : Int) * 10000) * (212877805902500845000 : Int) = (479345753553444373081 : Int) * 10000 * 425755611805001690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G000082C)) = N3.frac (479345753553444373081) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G000082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G000082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G000082C = N3.frac (479345753553444373081) (212877805902500845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := by simp only [q11EdgeS004G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (212877805902500845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (212877805902500845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (479345753553444373081 : Int) * 212877805902500845000 = (479345753553444373081 : Int) * 212877805902500845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G000082C = q11EdgeS004G000082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G000082Y_exact : ellYq q11LiteralS004G000082S = q11EdgeS004G000082Y := by
  have hBridge1 : q11LiteralS004G000082S = N3.frac (20299994800000000) (42575561180500169) := by simp only [q11LiteralS004G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (20299994800000000 : Int) * (42575561180500169 : Int) = (23243494046000000 : Int) * 200 * 42575561180500169 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G000082S) = N3.frac (23243494046000000) (42575561180500169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G000082S = (((229 : Rat) / 200) * q11LiteralS004G000082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G000082S = N3.frac (23243494046000000) (42575561180500169) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := by simp only [q11EdgeS004G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23243494046000000 : Int) * 42575561180500169 = (23243494046000000 : Int) * 42575561180500169 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G000082S = q11EdgeS004G000082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G000082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G000082S = q11EdgeS004G000082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G000082S = N3.frac (20299994800000000) (42575561180500169) := by simp only [q11LiteralS004G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (20299994800000000 : Int) * (42575561180500169 : Int) = (-25949483352840000 : Int) * 10000 * 42575561180500169 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G000082S) = N3.frac (-25949483352840000) (42575561180500169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G000082Xp = N3.frac (-25949483352840000) (42575561180500169) := by simp only [q11EdgeS004G000082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-25949483352840000 : Int) * 42575561180500169 = (-25949483352840000 : Int) * 42575561180500169 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G000082S) = q11EdgeS004G000082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G000082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G000082C = q11EdgeS004G000082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G000082C = N3.frac (37424438819499831) (42575561180500169) := by simp only [q11LiteralS004G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42575561180500169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8515112236100033800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (37424438819499831 : Int) * (8515112236100033800 : Int) = (8570196489665461299 : Int) * 200 * 42575561180500169 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G000082C) = N3.frac (8570196489665461299) (8515112236100033800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082Yp = N3.frac (8570196489665461299) (8515112236100033800) := by simp only [q11EdgeS004G000082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8515112236100033800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8515112236100033800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8570196489665461299 : Int) * 8515112236100033800 = (8570196489665461299 : Int) * 8515112236100033800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G000082C) = q11EdgeS004G000082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
