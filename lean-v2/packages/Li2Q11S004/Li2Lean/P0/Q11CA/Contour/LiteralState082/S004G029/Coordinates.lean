/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G029.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G029082X : Rat := ((740467020763990406921 : Rat) / 389284149374231645000)
def q11EdgeS004G029082Y : Rat := ((70945732582500000 : Rat) / 77856829874846329)
def q11EdgeS004G029082Xp : Rat := ((-79205179004550000 : Rat) / 77856829874846329)
def q11EdgeS004G029082Yp : Rat := ((10795785958660190659 : Rat) / 15571365974969265800)
theorem q11EdgeS004G029082X_exact : ellXq q11LiteralS004G029082C = q11EdgeS004G029082X := by
  have hBridge1 : q11LiteralS004G029082C = N3.frac (47143170125153671) (77856829874846329) := by simp only [q11LiteralS004G029082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (778568298748463290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (47143170125153671 : Int) * (778568298748463290000 : Int) = (602631143709839376393 : Int) * 10000 * 77856829874846329 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G029082C) = N3.frac (602631143709839376393) (778568298748463290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (778568298748463290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (389284149374231645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 778568298748463290000 + (602631143709839376393 : Int) * 10000) * (389284149374231645000 : Int) = (740467020763990406921 : Int) * 10000 * 778568298748463290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G029082C)) = N3.frac (740467020763990406921) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G029082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G029082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G029082C = N3.frac (740467020763990406921) (389284149374231645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := by simp only [q11EdgeS004G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (389284149374231645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (389284149374231645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (740467020763990406921 : Int) * 389284149374231645000 = (740467020763990406921 : Int) * 389284149374231645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G029082C = q11EdgeS004G029082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G029082Y_exact : ellYq q11LiteralS004G029082S = q11EdgeS004G029082Y := by
  have hBridge1 : q11LiteralS004G029082S = N3.frac (61961338500000000) (77856829874846329) := by simp only [q11LiteralS004G029082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (61961338500000000 : Int) * (77856829874846329 : Int) = (70945732582500000 : Int) * 200 * 77856829874846329 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G029082S) = N3.frac (70945732582500000) (77856829874846329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G029082S = (((229 : Rat) / 200) * q11LiteralS004G029082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G029082S = N3.frac (70945732582500000) (77856829874846329) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := by simp only [q11EdgeS004G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70945732582500000 : Int) * 77856829874846329 = (70945732582500000 : Int) * 77856829874846329 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G029082S = q11EdgeS004G029082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G029082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G029082S = q11EdgeS004G029082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G029082S = N3.frac (61961338500000000) (77856829874846329) := by simp only [q11LiteralS004G029082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (61961338500000000 : Int) * (77856829874846329 : Int) = (-79205179004550000 : Int) * 10000 * 77856829874846329 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G029082S) = N3.frac (-79205179004550000) (77856829874846329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G029082Xp = N3.frac (-79205179004550000) (77856829874846329) := by simp only [q11EdgeS004G029082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-79205179004550000 : Int) * 77856829874846329 = (-79205179004550000 : Int) * 77856829874846329 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G029082S) = q11EdgeS004G029082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G029082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G029082C = q11EdgeS004G029082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G029082C = N3.frac (47143170125153671) (77856829874846329) := by simp only [q11LiteralS004G029082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77856829874846329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15571365974969265800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (47143170125153671 : Int) * (15571365974969265800 : Int) = (10795785958660190659 : Int) * 200 * 77856829874846329 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G029082C) = N3.frac (10795785958660190659) (15571365974969265800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082Yp = N3.frac (10795785958660190659) (15571365974969265800) := by simp only [q11EdgeS004G029082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (15571365974969265800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15571365974969265800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10795785958660190659 : Int) * 15571365974969265800 = (10795785958660190659 : Int) * 15571365974969265800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G029082C) = q11EdgeS004G029082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
