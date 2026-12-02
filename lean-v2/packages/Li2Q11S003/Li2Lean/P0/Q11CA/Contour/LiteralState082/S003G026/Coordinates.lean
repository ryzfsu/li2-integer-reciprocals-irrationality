/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G026.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G026082X : Rat := ((750736794241190338009 : Rat) / 320910158181156205000)
def q11EdgeS003G026082Y : Rat := ((23479701477500000 : Rat) / 64182031636231241)
def q11EdgeS003G026082Xp : Rat := ((-26213189867850000 : Rat) / 64182031636231241)
def q11EdgeS003G026082Yp : Rat := ((13927314755303045811 : Rat) / 12836406327246248200)
theorem q11EdgeS003G026082X_exact : ellXq q11LiteralS003G026082C = q11EdgeS003G026082X := by
  have hBridge1 : q11LiteralS003G026082C = N3.frac (60817968363768759) (64182031636231241) := by simp only [q11LiteralS003G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (641820316362312410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (60817968363768759 : Int) * (641820316362312410000 : Int) = (777436089594056046297 : Int) * 10000 * 64182031636231241 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G026082C) = N3.frac (777436089594056046297) (641820316362312410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (641820316362312410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (320910158181156205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 641820316362312410000 + (777436089594056046297 : Int) * 10000) * (320910158181156205000 : Int) = (750736794241190338009 : Int) * 10000 * 641820316362312410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G026082C)) = N3.frac (750736794241190338009) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G026082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G026082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G026082C = N3.frac (750736794241190338009) (320910158181156205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := by simp only [q11EdgeS003G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (320910158181156205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (320910158181156205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (750736794241190338009 : Int) * 320910158181156205000 = (750736794241190338009 : Int) * 320910158181156205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G026082C = q11EdgeS003G026082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G026082Y_exact : ellYq q11LiteralS003G026082S = q11EdgeS003G026082Y := by
  have hBridge1 : q11LiteralS003G026082S = N3.frac (20506289500000000) (64182031636231241) := by simp only [q11LiteralS003G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (20506289500000000 : Int) * (64182031636231241 : Int) = (23479701477500000 : Int) * 200 * 64182031636231241 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G026082S) = N3.frac (23479701477500000) (64182031636231241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G026082S = (((229 : Rat) / 200) * q11LiteralS003G026082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G026082S = N3.frac (23479701477500000) (64182031636231241) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := by simp only [q11EdgeS003G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23479701477500000 : Int) * 64182031636231241 = (23479701477500000 : Int) * 64182031636231241 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G026082S = q11EdgeS003G026082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G026082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G026082S = q11EdgeS003G026082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G026082S = N3.frac (20506289500000000) (64182031636231241) := by simp only [q11LiteralS003G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (20506289500000000 : Int) * (64182031636231241 : Int) = (-26213189867850000 : Int) * 10000 * 64182031636231241 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G026082S) = N3.frac (-26213189867850000) (64182031636231241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G026082Xp = N3.frac (-26213189867850000) (64182031636231241) := by simp only [q11EdgeS003G026082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-26213189867850000 : Int) * 64182031636231241 = (-26213189867850000 : Int) * 64182031636231241 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G026082S) = q11EdgeS003G026082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G026082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G026082C = q11EdgeS003G026082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G026082C = N3.frac (60817968363768759) (64182031636231241) := by simp only [q11LiteralS003G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64182031636231241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12836406327246248200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (60817968363768759 : Int) * (12836406327246248200 : Int) = (13927314755303045811 : Int) * 200 * 64182031636231241 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G026082C) = N3.frac (13927314755303045811) (12836406327246248200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082Yp = N3.frac (13927314755303045811) (12836406327246248200) := by simp only [q11EdgeS003G026082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12836406327246248200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12836406327246248200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13927314755303045811 : Int) * 12836406327246248200 = (13927314755303045811 : Int) * 12836406327246248200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G026082C) = q11EdgeS003G026082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
