/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G021.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G021082X : Rat := ((2978505142607437752289 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082Y : Rat := ((226912629505000000 : Rat) / 289274111042026961)
def q11EdgeS004G021082Xp : Rat := ((-253329619472700000 : Rat) / 289274111042026961)
def q11EdgeS004G021082Yp : Rat := ((48256228571375825931 : Rat) / 57854822208405392200)
theorem q11EdgeS004G021082X_exact : ellXq q11LiteralS004G021082C = q11EdgeS004G021082X := by
  have hBridge1 : q11LiteralS004G021082C = N3.frac (210725888957973039) (289274111042026961) := by simp only [q11LiteralS004G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2892741110420269610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (210725888957973039 : Int) * (2892741110420269610000 : Int) = (2693709038549769357537 : Int) * 10000 * 289274111042026961 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G021082C) = N3.frac (2693709038549769357537) (2892741110420269610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2892741110420269610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1446370555210134805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2892741110420269610000 + (2693709038549769357537 : Int) * 10000) * (1446370555210134805000 : Int) = (2978505142607437752289 : Int) * 10000 * 2892741110420269610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G021082C)) = N3.frac (2978505142607437752289) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G021082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G021082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G021082C = N3.frac (2978505142607437752289) (1446370555210134805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := by simp only [q11EdgeS004G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1446370555210134805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1446370555210134805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2978505142607437752289 : Int) * 1446370555210134805000 = (2978505142607437752289 : Int) * 1446370555210134805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G021082C = q11EdgeS004G021082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G021082Y_exact : ellYq q11LiteralS004G021082S = q11EdgeS004G021082Y := by
  have hBridge1 : q11LiteralS004G021082S = N3.frac (198176969000000000) (289274111042026961) := by simp only [q11LiteralS004G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (198176969000000000 : Int) * (289274111042026961 : Int) = (226912629505000000 : Int) * 200 * 289274111042026961 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G021082S) = N3.frac (226912629505000000) (289274111042026961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G021082S = (((229 : Rat) / 200) * q11LiteralS004G021082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G021082S = N3.frac (226912629505000000) (289274111042026961) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := by simp only [q11EdgeS004G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (226912629505000000 : Int) * 289274111042026961 = (226912629505000000 : Int) * 289274111042026961 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G021082S = q11EdgeS004G021082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G021082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G021082S = q11EdgeS004G021082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G021082S = N3.frac (198176969000000000) (289274111042026961) := by simp only [q11LiteralS004G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (198176969000000000 : Int) * (289274111042026961 : Int) = (-253329619472700000 : Int) * 10000 * 289274111042026961 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G021082S) = N3.frac (-253329619472700000) (289274111042026961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G021082Xp = N3.frac (-253329619472700000) (289274111042026961) := by simp only [q11EdgeS004G021082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-253329619472700000 : Int) * 289274111042026961 = (-253329619472700000 : Int) * 289274111042026961 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G021082S) = q11EdgeS004G021082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G021082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G021082C = q11EdgeS004G021082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G021082C = N3.frac (210725888957973039) (289274111042026961) := by simp only [q11LiteralS004G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (289274111042026961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57854822208405392200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (210725888957973039 : Int) * (57854822208405392200 : Int) = (48256228571375825931 : Int) * 200 * 289274111042026961 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G021082C) = N3.frac (48256228571375825931) (57854822208405392200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082Yp = N3.frac (48256228571375825931) (57854822208405392200) := by simp only [q11EdgeS004G021082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (57854822208405392200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (57854822208405392200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (48256228571375825931 : Int) * 57854822208405392200 = (48256228571375825931 : Int) * 57854822208405392200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G021082C) = q11EdgeS004G021082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
