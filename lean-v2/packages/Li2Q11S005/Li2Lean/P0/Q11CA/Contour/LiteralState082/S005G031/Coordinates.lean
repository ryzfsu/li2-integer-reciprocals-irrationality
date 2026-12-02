/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G031082X : Rat := ((-18456321075330626639 : Rat) / 455325664616049445000)
def q11EdgeS005G031082Y : Rat := ((42254340473125000 : Rat) / 91065132923209889)
def q11EdgeS005G031082Xp : Rat := ((-47173557577987500 : Rat) / 91065132923209889)
def q11EdgeS005G031082Yp : Rat := ((-19064852939415064581 : Rat) / 18213026584641977800)
theorem q11EdgeS005G031082X_exact : ellXq q11LiteralS005G031082C = q11EdgeS005G031082X := by
  have hBridge1 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (910651329232098890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-83252632923209889 : Int) * (910651329232098890000 : Int) = (-1064218406657392011087 : Int) * 10000 * 91065132923209889 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G031082C) = N3.frac (-1064218406657392011087) (910651329232098890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (910651329232098890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 910651329232098890000 + (-1064218406657392011087 : Int) * 10000) * (455325664616049445000 : Int) = (-18456321075330626639 : Int) * 10000 * 910651329232098890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G031082C)) = N3.frac (-18456321075330626639) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G031082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G031082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G031082C = N3.frac (-18456321075330626639) (455325664616049445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-18456321075330626639 : Int) * 455325664616049445000 = (-18456321075330626639 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G031082C = q11EdgeS005G031082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G031082Y_exact : ellYq q11LiteralS005G031082S = q11EdgeS005G031082Y := by
  have hBridge1 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (36903354125000000 : Int) * (91065132923209889 : Int) = (42254340473125000 : Int) * 200 * 91065132923209889 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G031082S) = N3.frac (42254340473125000) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G031082S = (((229 : Rat) / 200) * q11LiteralS005G031082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G031082S = N3.frac (42254340473125000) (91065132923209889) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * 91065132923209889 = (42254340473125000 : Int) * 91065132923209889 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G031082S = q11EdgeS005G031082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G031082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G031082S = q11EdgeS005G031082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (36903354125000000 : Int) * (91065132923209889 : Int) = (-47173557577987500 : Int) * 10000 * 91065132923209889 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G031082S) = N3.frac (-47173557577987500) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G031082Xp = N3.frac (-47173557577987500) (91065132923209889) := by simp only [q11EdgeS005G031082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-47173557577987500 : Int) * 91065132923209889 = (-47173557577987500 : Int) * 91065132923209889 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G031082S) = q11EdgeS005G031082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G031082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G031082C = q11EdgeS005G031082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-83252632923209889 : Int) * (18213026584641977800 : Int) = (-19064852939415064581 : Int) * 200 * 91065132923209889 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G031082C) = N3.frac (-19064852939415064581) (18213026584641977800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082Yp = N3.frac (-19064852939415064581) (18213026584641977800) := by simp only [q11EdgeS005G031082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-19064852939415064581 : Int) * 18213026584641977800 = (-19064852939415064581 : Int) * 18213026584641977800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G031082C) = q11EdgeS005G031082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
