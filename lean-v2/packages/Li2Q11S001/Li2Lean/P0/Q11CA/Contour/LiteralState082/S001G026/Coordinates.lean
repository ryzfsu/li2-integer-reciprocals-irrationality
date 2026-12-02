/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G026.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G026082X : Rat := ((12030042883194277978481 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082Y : Rat := ((116902523730000000 : Rat) / 1002606014388444769)
def q11EdgeS001G026082Xp : Rat := ((-130512223654200000 : Rat) / 1002606014388444769)
def q11EdgeS001G026082Yp : Rat := ((228403222705046147899 : Rat) / 200521202877688953800)
theorem q11EdgeS001G026082X_exact : ellXq q11LiteralS001G026082C = q11EdgeS001G026082X := by
  have hBridge1 : q11LiteralS001G026082C = N3.frac (997393985611555231) (1002606014388444769) := by simp only [q11LiteralS001G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10026060143884447690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (997393985611555231 : Int) * (10026060143884447690000 : Int) = (12749687318072510517873 : Int) * 10000 * 1002606014388444769 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G026082C) = N3.frac (12749687318072510517873) (10026060143884447690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10026060143884447690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5013030071942223845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10026060143884447690000 + (12749687318072510517873 : Int) * 10000) * (5013030071942223845000 : Int) = (12030042883194277978481 : Int) * 10000 * 10026060143884447690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G026082C)) = N3.frac (12030042883194277978481) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G026082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G026082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G026082C = N3.frac (12030042883194277978481) (5013030071942223845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := by simp only [q11EdgeS001G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5013030071942223845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5013030071942223845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12030042883194277978481 : Int) * 5013030071942223845000 = (12030042883194277978481 : Int) * 5013030071942223845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G026082C = q11EdgeS001G026082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G026082Y_exact : ellYq q11LiteralS001G026082S = q11EdgeS001G026082Y := by
  have hBridge1 : q11LiteralS001G026082S = N3.frac (102098274000000000) (1002606014388444769) := by simp only [q11LiteralS001G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (102098274000000000 : Int) * (1002606014388444769 : Int) = (116902523730000000 : Int) * 200 * 1002606014388444769 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G026082S) = N3.frac (116902523730000000) (1002606014388444769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G026082S = (((229 : Rat) / 200) * q11LiteralS001G026082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G026082S = N3.frac (116902523730000000) (1002606014388444769) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := by simp only [q11EdgeS001G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (116902523730000000 : Int) * 1002606014388444769 = (116902523730000000 : Int) * 1002606014388444769 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G026082S = q11EdgeS001G026082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G026082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G026082S = q11EdgeS001G026082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G026082S = N3.frac (102098274000000000) (1002606014388444769) := by simp only [q11LiteralS001G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (102098274000000000 : Int) * (1002606014388444769 : Int) = (-130512223654200000 : Int) * 10000 * 1002606014388444769 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G026082S) = N3.frac (-130512223654200000) (1002606014388444769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G026082Xp = N3.frac (-130512223654200000) (1002606014388444769) := by simp only [q11EdgeS001G026082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-130512223654200000 : Int) * 1002606014388444769 = (-130512223654200000 : Int) * 1002606014388444769 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G026082S) = q11EdgeS001G026082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G026082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G026082C = q11EdgeS001G026082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G026082C = N3.frac (997393985611555231) (1002606014388444769) := by simp only [q11LiteralS001G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200521202877688953800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (997393985611555231 : Int) * (200521202877688953800 : Int) = (228403222705046147899 : Int) * 200 * 1002606014388444769 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G026082C) = N3.frac (228403222705046147899) (200521202877688953800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082Yp = N3.frac (228403222705046147899) (200521202877688953800) := by simp only [q11EdgeS001G026082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200521202877688953800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200521202877688953800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228403222705046147899 : Int) * 200521202877688953800 = (228403222705046147899 : Int) * 200521202877688953800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G026082C) = q11EdgeS001G026082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
