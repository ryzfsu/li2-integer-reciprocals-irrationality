/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G009.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G009082X : Rat := ((12030916453220291240521 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082Y : Rat := ((86983994330000000 : Rat) / 1001442805299212729)
def q11EdgeS001G009082Xp : Rat := ((-97110602578200000 : Rat) / 1001442805299212729)
def q11EdgeS001G009082Yp : Rat := ((228669597586480285059 : Rat) / 200288561059842545800)
theorem q11EdgeS001G009082X_exact : ellXq q11LiteralS001G009082C = q11EdgeS001G009082X := by
  have hBridge1 : q11LiteralS001G009082C = N3.frac (998557194700787271) (1001442805299212729) := by simp only [q11LiteralS001G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10014428052992127290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (998557194700787271 : Int) * (10014428052992127290000 : Int) = (12764556619860163685193 : Int) * 10000 * 1001442805299212729 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G009082C) = N3.frac (12764556619860163685193) (10014428052992127290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10014428052992127290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5007214026496063645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10014428052992127290000 + (12764556619860163685193 : Int) * 10000) * (5007214026496063645000 : Int) = (12030916453220291240521 : Int) * 10000 * 10014428052992127290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G009082C)) = N3.frac (12030916453220291240521) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G009082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G009082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G009082C = N3.frac (12030916453220291240521) (5007214026496063645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := by simp only [q11EdgeS001G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5007214026496063645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5007214026496063645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12030916453220291240521 : Int) * 5007214026496063645000 = (12030916453220291240521 : Int) * 5007214026496063645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G009082C = q11EdgeS001G009082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G009082Y_exact : ellYq q11LiteralS001G009082S = q11EdgeS001G009082Y := by
  have hBridge1 : q11LiteralS001G009082S = N3.frac (75968554000000000) (1001442805299212729) := by simp only [q11LiteralS001G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (75968554000000000 : Int) * (1001442805299212729 : Int) = (86983994330000000 : Int) * 200 * 1001442805299212729 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G009082S) = N3.frac (86983994330000000) (1001442805299212729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G009082S = (((229 : Rat) / 200) * q11LiteralS001G009082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G009082S = N3.frac (86983994330000000) (1001442805299212729) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := by simp only [q11EdgeS001G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (86983994330000000 : Int) * 1001442805299212729 = (86983994330000000 : Int) * 1001442805299212729 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G009082S = q11EdgeS001G009082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G009082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G009082S = q11EdgeS001G009082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G009082S = N3.frac (75968554000000000) (1001442805299212729) := by simp only [q11LiteralS001G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (75968554000000000 : Int) * (1001442805299212729 : Int) = (-97110602578200000 : Int) * 10000 * 1001442805299212729 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G009082S) = N3.frac (-97110602578200000) (1001442805299212729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G009082Xp = N3.frac (-97110602578200000) (1001442805299212729) := by simp only [q11EdgeS001G009082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-97110602578200000 : Int) * 1001442805299212729 = (-97110602578200000 : Int) * 1001442805299212729 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G009082S) = q11EdgeS001G009082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G009082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G009082C = q11EdgeS001G009082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G009082C = N3.frac (998557194700787271) (1001442805299212729) := by simp only [q11LiteralS001G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200288561059842545800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (998557194700787271 : Int) * (200288561059842545800 : Int) = (228669597586480285059 : Int) * 200 * 1001442805299212729 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G009082C) = N3.frac (228669597586480285059) (200288561059842545800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082Yp = N3.frac (228669597586480285059) (200288561059842545800) := by simp only [q11EdgeS001G009082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200288561059842545800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200288561059842545800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228669597586480285059 : Int) * 200288561059842545800 = (228669597586480285059 : Int) * 200288561059842545800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G009082C) = q11EdgeS001G009082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
