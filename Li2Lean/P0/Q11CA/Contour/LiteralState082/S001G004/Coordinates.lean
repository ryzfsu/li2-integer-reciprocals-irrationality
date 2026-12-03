/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G004.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G004082X : Rat := ((751945278600549850361 : Rat) / 312864323564914445000)
def q11EdgeS001G004082Y : Rat := ((4886907517500000 : Rat) / 62572864712982889)
def q11EdgeS001G004082Xp : Rat := ((-5455837449450000 : Rat) / 62572864712982889)
def q11EdgeS001G004082Yp : Rat := ((14295813980726918419 : Rat) / 12514572942596577800)
theorem q11EdgeS001G004082X_exact : ellXq q11LiteralS001G004082C = q11EdgeS001G004082X := by
  have hBridge1 : q11LiteralS001G004082C = N3.frac (62427135287017111) (62572864712982889) := by simp only [q11LiteralS001G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (625728647129828890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62427135287017111 : Int) * (625728647129828890000 : Int) = (798006070373939729913 : Int) * 10000 * 62572864712982889 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G004082C) = N3.frac (798006070373939729913) (625728647129828890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (625728647129828890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (312864323564914445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 625728647129828890000 + (798006070373939729913 : Int) * 10000) * (312864323564914445000 : Int) = (751945278600549850361 : Int) * 10000 * 625728647129828890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G004082C)) = N3.frac (751945278600549850361) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G004082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G004082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G004082C = N3.frac (751945278600549850361) (312864323564914445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := by simp only [q11EdgeS001G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (312864323564914445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (312864323564914445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751945278600549850361 : Int) * 312864323564914445000 = (751945278600549850361 : Int) * 312864323564914445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G004082C = q11EdgeS001G004082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G004082Y_exact : ellYq q11LiteralS001G004082S = q11EdgeS001G004082Y := by
  have hBridge1 : q11LiteralS001G004082S = N3.frac (4268041500000000) (62572864712982889) := by simp only [q11LiteralS001G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4268041500000000 : Int) * (62572864712982889 : Int) = (4886907517500000 : Int) * 200 * 62572864712982889 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G004082S) = N3.frac (4886907517500000) (62572864712982889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G004082S = (((229 : Rat) / 200) * q11LiteralS001G004082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G004082S = N3.frac (4886907517500000) (62572864712982889) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := by simp only [q11EdgeS001G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4886907517500000 : Int) * 62572864712982889 = (4886907517500000 : Int) * 62572864712982889 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G004082S = q11EdgeS001G004082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G004082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G004082S = q11EdgeS001G004082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G004082S = N3.frac (4268041500000000) (62572864712982889) := by simp only [q11LiteralS001G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4268041500000000 : Int) * (62572864712982889 : Int) = (-5455837449450000 : Int) * 10000 * 62572864712982889 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G004082S) = N3.frac (-5455837449450000) (62572864712982889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G004082Xp = N3.frac (-5455837449450000) (62572864712982889) := by simp only [q11EdgeS001G004082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5455837449450000 : Int) * 62572864712982889 = (-5455837449450000 : Int) * 62572864712982889 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G004082S) = q11EdgeS001G004082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G004082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G004082C = q11EdgeS001G004082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G004082C = N3.frac (62427135287017111) (62572864712982889) := by simp only [q11LiteralS001G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62572864712982889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12514572942596577800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62427135287017111 : Int) * (12514572942596577800 : Int) = (14295813980726918419 : Int) * 200 * 62572864712982889 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G004082C) = N3.frac (14295813980726918419) (12514572942596577800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082Yp = N3.frac (14295813980726918419) (12514572942596577800) := by simp only [q11EdgeS001G004082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12514572942596577800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12514572942596577800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14295813980726918419 : Int) * 12514572942596577800 = (14295813980726918419 : Int) * 12514572942596577800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G004082C) = q11EdgeS001G004082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
