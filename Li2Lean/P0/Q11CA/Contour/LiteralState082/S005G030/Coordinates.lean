/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G030082X : Rat := ((-320967795230860351039 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082Y : Rat := ((2410684164465000000 : Rat) / 4682713442384634289)
def q11EdgeS005G030082Xp : Rat := ((-2691334120031100000 : Rat) / 4682713442384634289)
def q11EdgeS005G030082Yp : Rat := ((-957841378306081252181 : Rat) / 936542688476926857800)
theorem q11EdgeS005G030082X_exact : ellXq q11LiteralS005G030082C = q11EdgeS005G030082X := by
  have hBridge1 : q11LiteralS005G030082C = N3.frac (-4182713442384634289) (4682713442384634289) := by simp only [q11LiteralS005G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (46827134423846342890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-4182713442384634289 : Int) * (46827134423846342890000 : Int) = (-53467625934002780116287 : Int) * 10000 * 4682713442384634289 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G030082C) = N3.frac (-53467625934002780116287) (46827134423846342890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (46827134423846342890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 46827134423846342890000 + (-53467625934002780116287 : Int) * 10000) * (23413567211923171445000 : Int) = (-320967795230860351039 : Int) * 10000 * 46827134423846342890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G030082C)) = N3.frac (-320967795230860351039) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G030082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G030082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G030082C = N3.frac (-320967795230860351039) (23413567211923171445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-320967795230860351039 : Int) * 23413567211923171445000 = (-320967795230860351039 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G030082C = q11EdgeS005G030082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G030082Y_exact : ellYq q11LiteralS005G030082S = q11EdgeS005G030082Y := by
  have hBridge1 : q11LiteralS005G030082S = N3.frac (2105401017000000000) (4682713442384634289) := by simp only [q11LiteralS005G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2105401017000000000 : Int) * (4682713442384634289 : Int) = (2410684164465000000 : Int) * 200 * 4682713442384634289 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G030082S) = N3.frac (2410684164465000000) (4682713442384634289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G030082S = (((229 : Rat) / 200) * q11LiteralS005G030082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G030082S = N3.frac (2410684164465000000) (4682713442384634289) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410684164465000000 : Int) * 4682713442384634289 = (2410684164465000000 : Int) * 4682713442384634289 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G030082S = q11EdgeS005G030082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G030082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G030082S = q11EdgeS005G030082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G030082S = N3.frac (2105401017000000000) (4682713442384634289) := by simp only [q11LiteralS005G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2105401017000000000 : Int) * (4682713442384634289 : Int) = (-2691334120031100000 : Int) * 10000 * 4682713442384634289 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G030082S) = N3.frac (-2691334120031100000) (4682713442384634289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G030082Xp = N3.frac (-2691334120031100000) (4682713442384634289) := by simp only [q11EdgeS005G030082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2691334120031100000 : Int) * 4682713442384634289 = (-2691334120031100000 : Int) * 4682713442384634289 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G030082S) = q11EdgeS005G030082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G030082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G030082C = q11EdgeS005G030082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G030082C = N3.frac (-4182713442384634289) (4682713442384634289) := by simp only [q11LiteralS005G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-4182713442384634289 : Int) * (936542688476926857800 : Int) = (-957841378306081252181 : Int) * 200 * 4682713442384634289 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G030082C) = N3.frac (-957841378306081252181) (936542688476926857800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082Yp = N3.frac (-957841378306081252181) (936542688476926857800) := by simp only [q11EdgeS005G030082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-957841378306081252181 : Int) * 936542688476926857800 = (-957841378306081252181 : Int) * 936542688476926857800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G030082C) = q11EdgeS005G030082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
