/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G013.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G013082X : Rat := ((3005492814552340495489 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082Y : Rat := ((66157448495000000 : Rat) / 253338462646683761)
def q11EdgeS003G013082Xp : Rat := ((-73859446647300000 : Rat) / 253338462646683761)
def q11EdgeS003G013082Yp : Rat := ((56485492053909418731 : Rat) / 50667692529336752200)
theorem q11EdgeS003G013082X_exact : ellXq q11LiteralS003G013082C = q11EdgeS003G013082X := by
  have hBridge1 : q11LiteralS003G013082C = N3.frac (246661537353316239) (253338462646683761) := by simp only [q11LiteralS003G013082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2533384626466837610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (246661537353316239 : Int) * (2533384626466837610000 : Int) = (3153074431987441483137 : Int) * 10000 * 253338462646683761 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G013082C) = N3.frac (3153074431987441483137) (2533384626466837610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2533384626466837610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1266692313233418805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2533384626466837610000 + (3153074431987441483137 : Int) * 10000) * (1266692313233418805000 : Int) = (3005492814552340495489 : Int) * 10000 * 2533384626466837610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G013082C)) = N3.frac (3005492814552340495489) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G013082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G013082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G013082C = N3.frac (3005492814552340495489) (1266692313233418805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := by simp only [q11EdgeS003G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1266692313233418805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1266692313233418805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3005492814552340495489 : Int) * 1266692313233418805000 = (3005492814552340495489 : Int) * 1266692313233418805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G013082C = q11EdgeS003G013082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G013082Y_exact : ellYq q11LiteralS003G013082S = q11EdgeS003G013082Y := by
  have hBridge1 : q11LiteralS003G013082S = N3.frac (57779431000000000) (253338462646683761) := by simp only [q11LiteralS003G013082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (57779431000000000 : Int) * (253338462646683761 : Int) = (66157448495000000 : Int) * 200 * 253338462646683761 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G013082S) = N3.frac (66157448495000000) (253338462646683761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G013082S = (((229 : Rat) / 200) * q11LiteralS003G013082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G013082S = N3.frac (66157448495000000) (253338462646683761) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := by simp only [q11EdgeS003G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66157448495000000 : Int) * 253338462646683761 = (66157448495000000 : Int) * 253338462646683761 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G013082S = q11EdgeS003G013082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G013082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G013082S = q11EdgeS003G013082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G013082S = N3.frac (57779431000000000) (253338462646683761) := by simp only [q11LiteralS003G013082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (57779431000000000 : Int) * (253338462646683761 : Int) = (-73859446647300000 : Int) * 10000 * 253338462646683761 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G013082S) = N3.frac (-73859446647300000) (253338462646683761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G013082Xp = N3.frac (-73859446647300000) (253338462646683761) := by simp only [q11EdgeS003G013082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-73859446647300000 : Int) * 253338462646683761 = (-73859446647300000 : Int) * 253338462646683761 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G013082S) = q11EdgeS003G013082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G013082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G013082C = q11EdgeS003G013082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G013082C = N3.frac (246661537353316239) (253338462646683761) := by simp only [q11LiteralS003G013082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (253338462646683761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50667692529336752200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (246661537353316239 : Int) * (50667692529336752200 : Int) = (56485492053909418731 : Int) * 200 * 253338462646683761 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G013082C) = N3.frac (56485492053909418731) (50667692529336752200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082Yp = N3.frac (56485492053909418731) (50667692529336752200) := by simp only [q11EdgeS003G013082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50667692529336752200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50667692529336752200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56485492053909418731 : Int) * 50667692529336752200 = (56485492053909418731 : Int) * 50667692529336752200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G013082C) = q11EdgeS003G013082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
