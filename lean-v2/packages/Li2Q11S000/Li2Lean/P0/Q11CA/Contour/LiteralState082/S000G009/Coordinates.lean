/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G009.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G009082X : Rat := ((3007990031669836222889 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082Y : Rat := ((4171543005000000 : Rat) / 250013273409006361)
def q11EdgeS000G009082Xp : Rat := ((-4657190762700000 : Rat) / 250013273409006361)
def q11EdgeS000G009082Yp : Rat := ((57246960389337543331 : Rat) / 50002654681801272200)
theorem q11EdgeS000G009082X_exact : ellXq q11LiteralS000G009082C = q11EdgeS000G009082X := by
  have hBridge1 : q11LiteralS000G009082C = N3.frac (249986726590993639) (250013273409006361) := by simp only [q11LiteralS000G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2500132734090063610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249986726590993639 : Int) * (2500132734090063610000 : Int) = (3195580326012671687337 : Int) * 10000 * 250013273409006361 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G009082C) = N3.frac (3195580326012671687337) (2500132734090063610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500132734090063610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1250066367045031805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2500132734090063610000 + (3195580326012671687337 : Int) * 10000) * (1250066367045031805000 : Int) = (3007990031669836222889 : Int) * 10000 * 2500132734090063610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G009082C)) = N3.frac (3007990031669836222889) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G009082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G009082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G009082C = N3.frac (3007990031669836222889) (1250066367045031805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := by simp only [q11EdgeS000G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1250066367045031805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1250066367045031805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007990031669836222889 : Int) * 1250066367045031805000 = (3007990031669836222889 : Int) * 1250066367045031805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G009082C = q11EdgeS000G009082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G009082Y_exact : ellYq q11LiteralS000G009082S = q11EdgeS000G009082Y := by
  have hBridge1 : q11LiteralS000G009082S = N3.frac (3643269000000000) (250013273409006361) := by simp only [q11LiteralS000G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3643269000000000 : Int) * (250013273409006361 : Int) = (4171543005000000 : Int) * 200 * 250013273409006361 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G009082S) = N3.frac (4171543005000000) (250013273409006361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G009082S = (((229 : Rat) / 200) * q11LiteralS000G009082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G009082S = N3.frac (4171543005000000) (250013273409006361) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := by simp only [q11EdgeS000G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4171543005000000 : Int) * 250013273409006361 = (4171543005000000 : Int) * 250013273409006361 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G009082S = q11EdgeS000G009082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G009082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G009082S = q11EdgeS000G009082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G009082S = N3.frac (3643269000000000) (250013273409006361) := by simp only [q11LiteralS000G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (3643269000000000 : Int) * (250013273409006361 : Int) = (-4657190762700000 : Int) * 10000 * 250013273409006361 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G009082S) = N3.frac (-4657190762700000) (250013273409006361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G009082Xp = N3.frac (-4657190762700000) (250013273409006361) := by simp only [q11EdgeS000G009082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4657190762700000 : Int) * 250013273409006361 = (-4657190762700000 : Int) * 250013273409006361 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G009082S) = q11EdgeS000G009082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G009082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G009082C = q11EdgeS000G009082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G009082C = N3.frac (249986726590993639) (250013273409006361) := by simp only [q11LiteralS000G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250013273409006361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50002654681801272200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249986726590993639 : Int) * (50002654681801272200 : Int) = (57246960389337543331 : Int) * 200 * 250013273409006361 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G009082C) = N3.frac (57246960389337543331) (50002654681801272200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082Yp = N3.frac (57246960389337543331) (50002654681801272200) := by simp only [q11EdgeS000G009082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50002654681801272200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50002654681801272200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57246960389337543331 : Int) * 50002654681801272200 = (57246960389337543331 : Int) * 50002654681801272200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G009082C) = q11EdgeS000G009082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
