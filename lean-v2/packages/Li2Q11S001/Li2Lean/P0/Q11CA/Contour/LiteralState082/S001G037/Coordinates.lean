/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G037.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G037082X : Rat := ((187958440810476208961 : Rat) / 78401692340371445000)
def q11EdgeS001G037082Y : Rat := ((2129408883750000 : Rat) / 15680338468074289)
def q11EdgeS001G037082Xp : Rat := ((-2377312992225000 : Rat) / 15680338468074289)
def q11EdgeS001G037082Yp : Rat := ((3565452490810987819 : Rat) / 3136067693614857800)
theorem q11EdgeS001G037082X_exact : ellXq q11LiteralS001G037082C = q11EdgeS001G037082X := by
  have hBridge1 : q11LiteralS001G037082C = N3.frac (15569661531925711) (15680338468074289) := by simp only [q11LiteralS001G037082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (156803384680742890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (15569661531925711 : Int) * (156803384680742890000 : Int) = (199026983362606363713 : Int) * 10000 * 15680338468074289 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G037082C) = N3.frac (199026983362606363713) (156803384680742890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (156803384680742890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78401692340371445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 156803384680742890000 + (199026983362606363713 : Int) * 10000) * (78401692340371445000 : Int) = (187958440810476208961 : Int) * 10000 * 156803384680742890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G037082C)) = N3.frac (187958440810476208961) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G037082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G037082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G037082C = N3.frac (187958440810476208961) (78401692340371445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := by simp only [q11EdgeS001G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (78401692340371445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78401692340371445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187958440810476208961 : Int) * 78401692340371445000 = (187958440810476208961 : Int) * 78401692340371445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G037082C = q11EdgeS001G037082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G037082Y_exact : ellYq q11LiteralS001G037082S = q11EdgeS001G037082Y := by
  have hBridge1 : q11LiteralS001G037082S = N3.frac (1859745750000000) (15680338468074289) := by simp only [q11LiteralS001G037082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1859745750000000 : Int) * (15680338468074289 : Int) = (2129408883750000 : Int) * 200 * 15680338468074289 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G037082S) = N3.frac (2129408883750000) (15680338468074289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G037082S = (((229 : Rat) / 200) * q11LiteralS001G037082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G037082S = N3.frac (2129408883750000) (15680338468074289) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := by simp only [q11EdgeS001G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2129408883750000 : Int) * 15680338468074289 = (2129408883750000 : Int) * 15680338468074289 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G037082S = q11EdgeS001G037082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G037082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G037082S = q11EdgeS001G037082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G037082S = N3.frac (1859745750000000) (15680338468074289) := by simp only [q11LiteralS001G037082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1859745750000000 : Int) * (15680338468074289 : Int) = (-2377312992225000 : Int) * 10000 * 15680338468074289 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G037082S) = N3.frac (-2377312992225000) (15680338468074289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G037082Xp = N3.frac (-2377312992225000) (15680338468074289) := by simp only [q11EdgeS001G037082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2377312992225000 : Int) * 15680338468074289 = (-2377312992225000 : Int) * 15680338468074289 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G037082S) = q11EdgeS001G037082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G037082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G037082C = q11EdgeS001G037082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G037082C = N3.frac (15569661531925711) (15680338468074289) := by simp only [q11LiteralS001G037082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15680338468074289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3136067693614857800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (15569661531925711 : Int) * (3136067693614857800 : Int) = (3565452490810987819 : Int) * 200 * 15680338468074289 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G037082C) = N3.frac (3565452490810987819) (3136067693614857800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082Yp = N3.frac (3565452490810987819) (3136067693614857800) := by simp only [q11EdgeS001G037082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3136067693614857800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3136067693614857800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3565452490810987819 : Int) * 3136067693614857800 = (3565452490810987819 : Int) * 3136067693614857800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G037082C) = q11EdgeS001G037082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
