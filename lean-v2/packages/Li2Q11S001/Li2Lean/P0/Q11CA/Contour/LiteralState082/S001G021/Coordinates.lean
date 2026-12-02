/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G021.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G021082X : Rat := ((19248522468778982441 : Rat) / 8017826439554045000)
def q11EdgeS001G021082Y : Rat := ((172958845200000 : Rat) / 1603565287910809)
def q11EdgeS001G021082Xp : Rat := ((-193094578008000 : Rat) / 1603565287910809)
def q11EdgeS001G021082Yp : Rat := ((365583549068424739 : Rat) / 320713057582161800)
theorem q11EdgeS001G021082X_exact : ellXq q11LiteralS001G021082C = q11EdgeS001G021082X := by
  have hBridge1 : q11LiteralS001G021082C = N3.frac (1596434712089191) (1603565287910809) := by simp only [q11LiteralS001G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16035652879108090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (1596434712089191 : Int) * (16035652879108090000 : Int) = (20407224924636128553 : Int) * 10000 * 1603565287910809 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G021082C) = N3.frac (20407224924636128553) (16035652879108090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16035652879108090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8017826439554045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 16035652879108090000 + (20407224924636128553 : Int) * 10000) * (8017826439554045000 : Int) = (19248522468778982441 : Int) * 10000 * 16035652879108090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G021082C)) = N3.frac (19248522468778982441) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G021082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G021082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G021082C = N3.frac (19248522468778982441) (8017826439554045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := by simp only [q11EdgeS001G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (8017826439554045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8017826439554045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19248522468778982441 : Int) * 8017826439554045000 = (19248522468778982441 : Int) * 8017826439554045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G021082C = q11EdgeS001G021082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G021082Y_exact : ellYq q11LiteralS001G021082S = q11EdgeS001G021082Y := by
  have hBridge1 : q11LiteralS001G021082S = N3.frac (151055760000000) (1603565287910809) := by simp only [q11LiteralS001G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (151055760000000 : Int) * (1603565287910809 : Int) = (172958845200000 : Int) * 200 * 1603565287910809 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G021082S) = N3.frac (172958845200000) (1603565287910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G021082S = (((229 : Rat) / 200) * q11LiteralS001G021082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G021082S = N3.frac (172958845200000) (1603565287910809) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := by simp only [q11EdgeS001G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (172958845200000 : Int) * 1603565287910809 = (172958845200000 : Int) * 1603565287910809 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G021082S = q11EdgeS001G021082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G021082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G021082S = q11EdgeS001G021082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G021082S = N3.frac (151055760000000) (1603565287910809) := by simp only [q11LiteralS001G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (151055760000000 : Int) * (1603565287910809 : Int) = (-193094578008000 : Int) * 10000 * 1603565287910809 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G021082S) = N3.frac (-193094578008000) (1603565287910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G021082Xp = N3.frac (-193094578008000) (1603565287910809) := by simp only [q11EdgeS001G021082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-193094578008000 : Int) * 1603565287910809 = (-193094578008000 : Int) * 1603565287910809 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G021082S) = q11EdgeS001G021082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G021082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G021082C = q11EdgeS001G021082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G021082C = N3.frac (1596434712089191) (1603565287910809) := by simp only [q11LiteralS001G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1603565287910809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (320713057582161800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1596434712089191 : Int) * (320713057582161800 : Int) = (365583549068424739 : Int) * 200 * 1603565287910809 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G021082C) = N3.frac (365583549068424739) (320713057582161800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082Yp = N3.frac (365583549068424739) (320713057582161800) := by simp only [q11EdgeS001G021082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (320713057582161800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (320713057582161800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (365583549068424739 : Int) * 320713057582161800 = (365583549068424739 : Int) * 320713057582161800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G021082C) = q11EdgeS001G021082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
