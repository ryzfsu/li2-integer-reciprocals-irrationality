/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G010082X : Rat := ((11071493311381885841281 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082Y : Rat := ((2589796923230000000 : Rat) / 2278970291102681969)
def q11EdgeS005G010082Xp : Rat := ((-2891299045384200000 : Rat) / 2278970291102681969)
def q11EdgeS005G010082Yp : Rat := ((-63884196662514170901 : Rat) / 455794058220536393800)
theorem q11EdgeS005G010082X_exact : ellXq q11LiteralS005G010082C = q11EdgeS005G010082X := by
  have hBridge1 : q11LiteralS005G010082C = N3.frac (-278970291102681969) (2278970291102681969) := by simp only [q11LiteralS005G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22789702911026819690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-278970291102681969 : Int) * (22789702911026819690000 : Int) = (-3566077231165583609727 : Int) * 10000 * 2278970291102681969 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G010082C) = N3.frac (-3566077231165583609727) (22789702911026819690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22789702911026819690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 22789702911026819690000 + (-3566077231165583609727 : Int) * 10000) * (11394851455513409845000 : Int) = (11071493311381885841281 : Int) * 10000 * 22789702911026819690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G010082C)) = N3.frac (11071493311381885841281) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G010082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G010082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G010082C = N3.frac (11071493311381885841281) (11394851455513409845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11071493311381885841281 : Int) * 11394851455513409845000 = (11071493311381885841281 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G010082C = q11EdgeS005G010082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G010082Y_exact : ellYq q11LiteralS005G010082S = q11EdgeS005G010082Y := by
  have hBridge1 : q11LiteralS005G010082S = N3.frac (2261831374000000000) (2278970291102681969) := by simp only [q11LiteralS005G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2261831374000000000 : Int) * (2278970291102681969 : Int) = (2589796923230000000 : Int) * 200 * 2278970291102681969 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G010082S) = N3.frac (2589796923230000000) (2278970291102681969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G010082S = (((229 : Rat) / 200) * q11LiteralS005G010082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G010082S = N3.frac (2589796923230000000) (2278970291102681969) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2589796923230000000 : Int) * 2278970291102681969 = (2589796923230000000 : Int) * 2278970291102681969 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G010082S = q11EdgeS005G010082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G010082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G010082S = q11EdgeS005G010082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G010082S = N3.frac (2261831374000000000) (2278970291102681969) := by simp only [q11LiteralS005G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2261831374000000000 : Int) * (2278970291102681969 : Int) = (-2891299045384200000 : Int) * 10000 * 2278970291102681969 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G010082S) = N3.frac (-2891299045384200000) (2278970291102681969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G010082Xp = N3.frac (-2891299045384200000) (2278970291102681969) := by simp only [q11EdgeS005G010082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2891299045384200000 : Int) * 2278970291102681969 = (-2891299045384200000 : Int) * 2278970291102681969 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G010082S) = q11EdgeS005G010082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G010082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G010082C = q11EdgeS005G010082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G010082C = N3.frac (-278970291102681969) (2278970291102681969) := by simp only [q11LiteralS005G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-278970291102681969 : Int) * (455794058220536393800 : Int) = (-63884196662514170901 : Int) * 200 * 2278970291102681969 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G010082C) = N3.frac (-63884196662514170901) (455794058220536393800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082Yp = N3.frac (-63884196662514170901) (455794058220536393800) := by simp only [q11EdgeS005G010082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-63884196662514170901 : Int) * 455794058220536393800 = (-63884196662514170901 : Int) * 455794058220536393800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G010082C) = q11EdgeS005G010082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
