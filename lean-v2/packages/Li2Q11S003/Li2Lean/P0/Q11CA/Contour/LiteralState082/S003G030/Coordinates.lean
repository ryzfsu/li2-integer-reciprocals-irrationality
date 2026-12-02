/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G030.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G030082X : Rat := ((732731371992277481 : Rat) / 316118710728845000)
def q11EdgeS003G030082Y : Rat := ((26467158046875 : Rat) / 63223742145769)
def q11EdgeS003G030082Xp : Rat := ((-59096887565625 : Rat) / 126447484291538)
def q11EdgeS003G030082Yp : Rat := ((13475864611118899 : Rat) / 12644748429153800)
theorem q11EdgeS003G030082X_exact : ellXq q11LiteralS003G030082C = q11EdgeS003G030082X := by
  have hBridge1 : q11LiteralS003G030082C = N3.frac (58846570354231) (63223742145769) := by simp only [q11LiteralS003G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63223742145769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (632237421457690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (58846570354231 : Int) * (632237421457690000 : Int) = (752235708838134873 : Int) * 10000 * 63223742145769 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G030082C) = N3.frac (752235708838134873) (632237421457690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (632237421457690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (316118710728845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 632237421457690000 + (752235708838134873 : Int) * 10000) * (316118710728845000 : Int) = (732731371992277481 : Int) * 10000 * 632237421457690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G030082C)) = N3.frac (732731371992277481) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G030082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G030082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G030082C = N3.frac (732731371992277481) (316118710728845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := by simp only [q11EdgeS003G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (316118710728845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (316118710728845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (732731371992277481 : Int) * 316118710728845000 = (732731371992277481 : Int) * 316118710728845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G030082C = q11EdgeS003G030082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G030082Y_exact : ellYq q11LiteralS003G030082S = q11EdgeS003G030082Y := by
  have hBridge1 : q11LiteralS003G030082S = N3.frac (23115421875000) (63223742145769) := by simp only [q11LiteralS003G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63223742145769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63223742145769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (23115421875000 : Int) * (63223742145769 : Int) = (26467158046875 : Int) * 200 * 63223742145769 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G030082S) = N3.frac (26467158046875) (63223742145769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G030082S = (((229 : Rat) / 200) * q11LiteralS003G030082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G030082S = N3.frac (26467158046875) (63223742145769) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := by simp only [q11EdgeS003G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (63223742145769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63223742145769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26467158046875 : Int) * 63223742145769 = (26467158046875 : Int) * 63223742145769 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G030082S = q11EdgeS003G030082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G030082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G030082S = q11EdgeS003G030082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G030082S = N3.frac (23115421875000) (63223742145769) := by simp only [q11LiteralS003G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63223742145769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (126447484291538 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (23115421875000 : Int) * (126447484291538 : Int) = (-59096887565625 : Int) * 10000 * 63223742145769 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G030082S) = N3.frac (-59096887565625) (126447484291538) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G030082Xp = N3.frac (-59096887565625) (126447484291538) := by simp only [q11EdgeS003G030082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (126447484291538 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (126447484291538 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-59096887565625 : Int) * 126447484291538 = (-59096887565625 : Int) * 126447484291538 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G030082S) = q11EdgeS003G030082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G030082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G030082C = q11EdgeS003G030082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G030082C = N3.frac (58846570354231) (63223742145769) := by simp only [q11LiteralS003G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63223742145769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12644748429153800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (58846570354231 : Int) * (12644748429153800 : Int) = (13475864611118899 : Int) * 200 * 63223742145769 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G030082C) = N3.frac (13475864611118899) (12644748429153800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082Yp = N3.frac (13475864611118899) (12644748429153800) := by simp only [q11EdgeS003G030082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12644748429153800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12644748429153800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13475864611118899 : Int) * 12644748429153800 = (13475864611118899 : Int) * 12644748429153800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G030082C) = q11EdgeS003G030082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
