/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G018.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G018082X : Rat := ((187932769399065476321 : Rat) / 78572607196634645000)
def q11EdgeS002G018082Y : Rat := ((2708376416250000 : Rat) / 15714521439326929)
def q11EdgeS002G018082Xp : Rat := ((-3023683469775000 : Rat) / 15714521439326929)
def q11EdgeS002G018082Yp : Rat := ((3557624590394133259 : Rat) / 3142904287865385800)
theorem q11EdgeS002G018082X_exact : ellXq q11LiteralS002G018082C = q11EdgeS002G018082X := by
  have hBridge1 : q11LiteralS002G018082C = N3.frac (15535478560673071) (15714521439326929) := by simp only [q11LiteralS002G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (157145214393269290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (15535478560673071 : Int) * (157145214393269290000 : Int) = (198590022441083866593 : Int) * 10000 * 15714521439326929 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G018082C) = N3.frac (198590022441083866593) (157145214393269290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (157145214393269290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78572607196634645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 157145214393269290000 + (198590022441083866593 : Int) * 10000) * (78572607196634645000 : Int) = (187932769399065476321 : Int) * 10000 * 157145214393269290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G018082C)) = N3.frac (187932769399065476321) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G018082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G018082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G018082C = N3.frac (187932769399065476321) (78572607196634645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := by simp only [q11EdgeS002G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (78572607196634645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78572607196634645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187932769399065476321 : Int) * 78572607196634645000 = (187932769399065476321 : Int) * 78572607196634645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G018082C = q11EdgeS002G018082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G018082Y_exact : ellYq q11LiteralS002G018082S = q11EdgeS002G018082Y := by
  have hBridge1 : q11LiteralS002G018082S = N3.frac (2365394250000000) (15714521439326929) := by simp only [q11LiteralS002G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2365394250000000 : Int) * (15714521439326929 : Int) = (2708376416250000 : Int) * 200 * 15714521439326929 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G018082S) = N3.frac (2708376416250000) (15714521439326929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G018082S = (((229 : Rat) / 200) * q11LiteralS002G018082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G018082S = N3.frac (2708376416250000) (15714521439326929) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := by simp only [q11EdgeS002G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2708376416250000 : Int) * 15714521439326929 = (2708376416250000 : Int) * 15714521439326929 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G018082S = q11EdgeS002G018082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G018082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G018082S = q11EdgeS002G018082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G018082S = N3.frac (2365394250000000) (15714521439326929) := by simp only [q11LiteralS002G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2365394250000000 : Int) * (15714521439326929 : Int) = (-3023683469775000 : Int) * 10000 * 15714521439326929 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G018082S) = N3.frac (-3023683469775000) (15714521439326929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G018082Xp = N3.frac (-3023683469775000) (15714521439326929) := by simp only [q11EdgeS002G018082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3023683469775000 : Int) * 15714521439326929 = (-3023683469775000 : Int) * 15714521439326929 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G018082S) = q11EdgeS002G018082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G018082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G018082C = q11EdgeS002G018082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G018082C = N3.frac (15535478560673071) (15714521439326929) := by simp only [q11LiteralS002G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15714521439326929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3142904287865385800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (15535478560673071 : Int) * (3142904287865385800 : Int) = (3557624590394133259 : Int) * 200 * 15714521439326929 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G018082C) = N3.frac (3557624590394133259) (3142904287865385800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082Yp = N3.frac (3557624590394133259) (3142904287865385800) := by simp only [q11EdgeS002G018082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3142904287865385800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3142904287865385800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3557624590394133259 : Int) * 3142904287865385800 = (3557624590394133259 : Int) * 3142904287865385800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G018082C) = q11EdgeS002G018082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
