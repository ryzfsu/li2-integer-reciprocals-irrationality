/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G023.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G023082X : Rat := ((12027247438792449858209 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082Y : Rat := ((182171054910000000 : Rat) / 1006328310529361041)
def q11EdgeS002G023082Xp : Rat := ((-203379265931400000 : Rat) / 1006328310529361041)
def q11EdgeS002G023082Yp : Rat := ((227550816888776321611 : Rat) / 201265662105872208200)
theorem q11EdgeS002G023082X_exact : ellXq q11LiteralS002G023082C = q11EdgeS002G023082X := by
  have hBridge1 : q11LiteralS002G023082C = N3.frac (993671689470638959) (1006328310529361041) := by simp only [q11LiteralS002G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10063283105293610410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (993671689470638959 : Int) * (10063283105293610410000 : Int) = (12702105206503177812897 : Int) * 10000 * 1006328310529361041 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G023082C) = N3.frac (12702105206503177812897) (10063283105293610410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10063283105293610410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5031641552646805205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10063283105293610410000 + (12702105206503177812897 : Int) * 10000) * (5031641552646805205000 : Int) = (12027247438792449858209 : Int) * 10000 * 10063283105293610410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G023082C)) = N3.frac (12027247438792449858209) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G023082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G023082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G023082C = N3.frac (12027247438792449858209) (5031641552646805205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := by simp only [q11EdgeS002G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5031641552646805205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5031641552646805205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12027247438792449858209 : Int) * 5031641552646805205000 = (12027247438792449858209 : Int) * 5031641552646805205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G023082C = q11EdgeS002G023082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G023082Y_exact : ellYq q11LiteralS002G023082S = q11EdgeS002G023082Y := by
  have hBridge1 : q11LiteralS002G023082S = N3.frac (159101358000000000) (1006328310529361041) := by simp only [q11LiteralS002G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (159101358000000000 : Int) * (1006328310529361041 : Int) = (182171054910000000 : Int) * 200 * 1006328310529361041 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G023082S) = N3.frac (182171054910000000) (1006328310529361041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G023082S = (((229 : Rat) / 200) * q11LiteralS002G023082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G023082S = N3.frac (182171054910000000) (1006328310529361041) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := by simp only [q11EdgeS002G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (182171054910000000 : Int) * 1006328310529361041 = (182171054910000000 : Int) * 1006328310529361041 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G023082S = q11EdgeS002G023082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G023082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G023082S = q11EdgeS002G023082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G023082S = N3.frac (159101358000000000) (1006328310529361041) := by simp only [q11LiteralS002G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (159101358000000000 : Int) * (1006328310529361041 : Int) = (-203379265931400000 : Int) * 10000 * 1006328310529361041 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G023082S) = N3.frac (-203379265931400000) (1006328310529361041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G023082Xp = N3.frac (-203379265931400000) (1006328310529361041) := by simp only [q11EdgeS002G023082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-203379265931400000 : Int) * 1006328310529361041 = (-203379265931400000 : Int) * 1006328310529361041 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G023082S) = q11EdgeS002G023082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G023082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G023082C = q11EdgeS002G023082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G023082C = N3.frac (993671689470638959) (1006328310529361041) := by simp only [q11LiteralS002G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201265662105872208200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (993671689470638959 : Int) * (201265662105872208200 : Int) = (227550816888776321611 : Int) * 200 * 1006328310529361041 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G023082C) = N3.frac (227550816888776321611) (201265662105872208200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082Yp = N3.frac (227550816888776321611) (201265662105872208200) := by simp only [q11EdgeS002G023082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201265662105872208200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201265662105872208200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227550816888776321611 : Int) * 201265662105872208200 = (227550816888776321611 : Int) * 201265662105872208200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G023082C) = q11EdgeS002G023082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
