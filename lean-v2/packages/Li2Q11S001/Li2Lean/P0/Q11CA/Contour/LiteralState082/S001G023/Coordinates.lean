/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G023.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G023082X : Rat := ((751888484710907638369 : Rat) / 313242445333504405000)
def q11EdgeS001G023082Y : Rat := ((6976261152500000 : Rat) / 62648489066700881)
def q11EdgeS001G023082Xp : Rat := ((-7788431992350000 : Rat) / 62648489066700881)
def q11EdgeS001G023082Yp : Rat := ((14278496003725498251 : Rat) / 12529697813340176200)
theorem q11EdgeS001G023082X_exact : ellXq q11LiteralS001G023082C = q11EdgeS001G023082X := by
  have hBridge1 : q11LiteralS001G023082C = N3.frac (62351510933299119) (62648489066700881) := by simp only [q11LiteralS001G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (626484890667008810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62351510933299119 : Int) * (626484890667008810000 : Int) = (797039364260362638177 : Int) * 10000 * 62648489066700881 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G023082C) = N3.frac (797039364260362638177) (626484890667008810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (626484890667008810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (313242445333504405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 626484890667008810000 + (797039364260362638177 : Int) * 10000) * (313242445333504405000 : Int) = (751888484710907638369 : Int) * 10000 * 626484890667008810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G023082C)) = N3.frac (751888484710907638369) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G023082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G023082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G023082C = N3.frac (751888484710907638369) (313242445333504405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := by simp only [q11EdgeS001G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (313242445333504405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313242445333504405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751888484710907638369 : Int) * 313242445333504405000 = (751888484710907638369 : Int) * 313242445333504405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G023082C = q11EdgeS001G023082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G023082Y_exact : ellYq q11LiteralS001G023082S = q11EdgeS001G023082Y := by
  have hBridge1 : q11LiteralS001G023082S = N3.frac (6092804500000000) (62648489066700881) := by simp only [q11LiteralS001G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (6092804500000000 : Int) * (62648489066700881 : Int) = (6976261152500000 : Int) * 200 * 62648489066700881 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G023082S) = N3.frac (6976261152500000) (62648489066700881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G023082S = (((229 : Rat) / 200) * q11LiteralS001G023082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G023082S = N3.frac (6976261152500000) (62648489066700881) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := by simp only [q11EdgeS001G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6976261152500000 : Int) * 62648489066700881 = (6976261152500000 : Int) * 62648489066700881 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G023082S = q11EdgeS001G023082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G023082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G023082S = q11EdgeS001G023082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G023082S = N3.frac (6092804500000000) (62648489066700881) := by simp only [q11LiteralS001G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (6092804500000000 : Int) * (62648489066700881 : Int) = (-7788431992350000 : Int) * 10000 * 62648489066700881 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G023082S) = N3.frac (-7788431992350000) (62648489066700881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G023082Xp = N3.frac (-7788431992350000) (62648489066700881) := by simp only [q11EdgeS001G023082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-7788431992350000 : Int) * 62648489066700881 = (-7788431992350000 : Int) * 62648489066700881 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G023082S) = q11EdgeS001G023082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G023082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G023082C = q11EdgeS001G023082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G023082C = N3.frac (62351510933299119) (62648489066700881) := by simp only [q11LiteralS001G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62648489066700881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12529697813340176200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62351510933299119 : Int) * (12529697813340176200 : Int) = (14278496003725498251 : Int) * 200 * 62648489066700881 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G023082C) = N3.frac (14278496003725498251) (12529697813340176200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082Yp = N3.frac (14278496003725498251) (12529697813340176200) := by simp only [q11EdgeS001G023082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12529697813340176200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12529697813340176200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14278496003725498251 : Int) * 12529697813340176200 = (14278496003725498251 : Int) * 12529697813340176200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G023082C) = q11EdgeS001G023082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
