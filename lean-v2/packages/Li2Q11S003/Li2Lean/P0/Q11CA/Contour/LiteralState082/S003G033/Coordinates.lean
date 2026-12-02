/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G033.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G033082X : Rat := ((2999838223325144953561 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082Y : Rat := ((119365238965000000 : Rat) / 260867878395279689)
def q11EdgeS003G033082Xp : Rat := ((-133261646261100000 : Rat) / 260867878395279689)
def q11EdgeS003G033082Yp : Rat := ((54761255847480951219 : Rat) / 52173575679055937800)
theorem q11EdgeS003G033082X_exact : ellXq q11LiteralS003G033082C = q11EdgeS003G033082X := by
  have hBridge1 : q11LiteralS003G033082C = N3.frac (239132121604720311) (260867878395279689) := by simp only [q11LiteralS003G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2608678783952796890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (239132121604720311 : Int) * (2608678783952796890000 : Int) = (3056825910473139735513 : Int) * 10000 * 260867878395279689 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G033082C) = N3.frac (3056825910473139735513) (2608678783952796890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2608678783952796890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1304339391976398445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2608678783952796890000 + (3056825910473139735513 : Int) * 10000) * (1304339391976398445000 : Int) = (2999838223325144953561 : Int) * 10000 * 2608678783952796890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G033082C)) = N3.frac (2999838223325144953561) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G033082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G033082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G033082C = N3.frac (2999838223325144953561) (1304339391976398445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := by simp only [q11EdgeS003G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1304339391976398445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1304339391976398445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2999838223325144953561 : Int) * 1304339391976398445000 = (2999838223325144953561 : Int) * 1304339391976398445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G033082C = q11EdgeS003G033082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G033082Y_exact : ellYq q11LiteralS003G033082S = q11EdgeS003G033082Y := by
  have hBridge1 : q11LiteralS003G033082S = N3.frac (104249117000000000) (260867878395279689) := by simp only [q11LiteralS003G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (104249117000000000 : Int) * (260867878395279689 : Int) = (119365238965000000 : Int) * 200 * 260867878395279689 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G033082S) = N3.frac (119365238965000000) (260867878395279689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G033082S = (((229 : Rat) / 200) * q11LiteralS003G033082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G033082S = N3.frac (119365238965000000) (260867878395279689) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := by simp only [q11EdgeS003G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (119365238965000000 : Int) * 260867878395279689 = (119365238965000000 : Int) * 260867878395279689 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G033082S = q11EdgeS003G033082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G033082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G033082S = q11EdgeS003G033082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G033082S = N3.frac (104249117000000000) (260867878395279689) := by simp only [q11LiteralS003G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (104249117000000000 : Int) * (260867878395279689 : Int) = (-133261646261100000 : Int) * 10000 * 260867878395279689 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G033082S) = N3.frac (-133261646261100000) (260867878395279689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G033082Xp = N3.frac (-133261646261100000) (260867878395279689) := by simp only [q11EdgeS003G033082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-133261646261100000 : Int) * 260867878395279689 = (-133261646261100000 : Int) * 260867878395279689 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G033082S) = q11EdgeS003G033082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G033082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G033082C = q11EdgeS003G033082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G033082C = N3.frac (239132121604720311) (260867878395279689) := by simp only [q11LiteralS003G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (260867878395279689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52173575679055937800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (239132121604720311 : Int) * (52173575679055937800 : Int) = (54761255847480951219 : Int) * 200 * 260867878395279689 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G033082C) = N3.frac (54761255847480951219) (52173575679055937800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082Yp = N3.frac (54761255847480951219) (52173575679055937800) := by simp only [q11EdgeS003G033082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (52173575679055937800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (52173575679055937800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (54761255847480951219 : Int) * 52173575679055937800 = (54761255847480951219 : Int) * 52173575679055937800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G033082C) = q11EdgeS003G033082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
