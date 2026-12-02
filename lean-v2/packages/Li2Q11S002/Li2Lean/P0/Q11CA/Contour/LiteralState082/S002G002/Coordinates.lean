/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G002.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G002082X : Rat := ((481159399802729526169 : Rat) / 200802930740815405000)
def q11EdgeS002G002082Y : Rat := ((5803894622000000 : Rat) / 40160586148163081)
def q11EdgeS002G002082Xp : Rat := ((-6479579471880000 : Rat) / 40160586148163081)
def q11EdgeS002G002082Yp : Rat := ((9123225772070654451 : Rat) / 8032117229632616200)
theorem q11EdgeS002G002082X_exact : ellXq q11LiteralS002G002082C = q11EdgeS002G002082X := by
  have hBridge1 : q11LiteralS002G002082C = N3.frac (39839413851836919) (40160586148163081) := by simp only [q11LiteralS002G002082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (401605861481630810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (39839413851836919 : Int) * (401605861481630810000 : Int) = (509267227268031335577 : Int) * 10000 * 40160586148163081 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G002082C) = N3.frac (509267227268031335577) (401605861481630810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (401605861481630810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200802930740815405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 401605861481630810000 + (509267227268031335577 : Int) * 10000) * (200802930740815405000 : Int) = (481159399802729526169 : Int) * 10000 * 401605861481630810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G002082C)) = N3.frac (481159399802729526169) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G002082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G002082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G002082C = N3.frac (481159399802729526169) (200802930740815405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := by simp only [q11EdgeS002G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (200802930740815405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200802930740815405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481159399802729526169 : Int) * 200802930740815405000 = (481159399802729526169 : Int) * 200802930740815405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G002082C = q11EdgeS002G002082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G002082Y_exact : ellYq q11LiteralS002G002082S = q11EdgeS002G002082Y := by
  have hBridge1 : q11LiteralS002G002082S = N3.frac (5068903600000000) (40160586148163081) := by simp only [q11LiteralS002G002082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (5068903600000000 : Int) * (40160586148163081 : Int) = (5803894622000000 : Int) * 200 * 40160586148163081 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G002082S) = N3.frac (5803894622000000) (40160586148163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G002082S = (((229 : Rat) / 200) * q11LiteralS002G002082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G002082S = N3.frac (5803894622000000) (40160586148163081) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := by simp only [q11EdgeS002G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5803894622000000 : Int) * 40160586148163081 = (5803894622000000 : Int) * 40160586148163081 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G002082S = q11EdgeS002G002082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G002082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G002082S = q11EdgeS002G002082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G002082S = N3.frac (5068903600000000) (40160586148163081) := by simp only [q11LiteralS002G002082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (5068903600000000 : Int) * (40160586148163081 : Int) = (-6479579471880000 : Int) * 10000 * 40160586148163081 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G002082S) = N3.frac (-6479579471880000) (40160586148163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G002082Xp = N3.frac (-6479579471880000) (40160586148163081) := by simp only [q11EdgeS002G002082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6479579471880000 : Int) * 40160586148163081 = (-6479579471880000 : Int) * 40160586148163081 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G002082S) = q11EdgeS002G002082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G002082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G002082C = q11EdgeS002G002082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G002082C = N3.frac (39839413851836919) (40160586148163081) := by simp only [q11LiteralS002G002082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40160586148163081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8032117229632616200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39839413851836919 : Int) * (8032117229632616200 : Int) = (9123225772070654451 : Int) * 200 * 40160586148163081 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G002082C) = N3.frac (9123225772070654451) (8032117229632616200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082Yp = N3.frac (9123225772070654451) (8032117229632616200) := by simp only [q11EdgeS002G002082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8032117229632616200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8032117229632616200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9123225772070654451 : Int) * 8032117229632616200 = (9123225772070654451 : Int) * 8032117229632616200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G002082C) = q11EdgeS002G002082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
