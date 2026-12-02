/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G017.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G017082X : Rat := ((3007634355654167670289 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082Y : Rat := ((25264746745000000 : Rat) / 250486876625608961)
def q11EdgeS001G017082Xp : Rat := ((-28206048702300000 : Rat) / 250486876625608961)
def q11EdgeS001G017082Yp : Rat := ((57138505252735547931 : Rat) / 50097375325121792200)
theorem q11EdgeS001G017082X_exact : ellXq q11LiteralS001G017082C = q11EdgeS001G017082X := by
  have hBridge1 : q11LiteralS001G017082C = N3.frac (249513123374391039) (250486876625608961) := by simp only [q11LiteralS001G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2504868766256089610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249513123374391039 : Int) * (2504868766256089610000 : Int) = (3189526256094840651537 : Int) * 10000 * 250486876625608961 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G017082C) = N3.frac (3189526256094840651537) (2504868766256089610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2504868766256089610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1252434383128044805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2504868766256089610000 + (3189526256094840651537 : Int) * 10000) * (1252434383128044805000 : Int) = (3007634355654167670289 : Int) * 10000 * 2504868766256089610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G017082C)) = N3.frac (3007634355654167670289) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G017082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G017082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G017082C = N3.frac (3007634355654167670289) (1252434383128044805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := by simp only [q11EdgeS001G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1252434383128044805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1252434383128044805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007634355654167670289 : Int) * 1252434383128044805000 = (3007634355654167670289 : Int) * 1252434383128044805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G017082C = q11EdgeS001G017082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G017082Y_exact : ellYq q11LiteralS001G017082S = q11EdgeS001G017082Y := by
  have hBridge1 : q11LiteralS001G017082S = N3.frac (22065281000000000) (250486876625608961) := by simp only [q11LiteralS001G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (22065281000000000 : Int) * (250486876625608961 : Int) = (25264746745000000 : Int) * 200 * 250486876625608961 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G017082S) = N3.frac (25264746745000000) (250486876625608961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G017082S = (((229 : Rat) / 200) * q11LiteralS001G017082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G017082S = N3.frac (25264746745000000) (250486876625608961) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := by simp only [q11EdgeS001G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25264746745000000 : Int) * 250486876625608961 = (25264746745000000 : Int) * 250486876625608961 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G017082S = q11EdgeS001G017082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G017082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G017082S = q11EdgeS001G017082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G017082S = N3.frac (22065281000000000) (250486876625608961) := by simp only [q11LiteralS001G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (22065281000000000 : Int) * (250486876625608961 : Int) = (-28206048702300000 : Int) * 10000 * 250486876625608961 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G017082S) = N3.frac (-28206048702300000) (250486876625608961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G017082Xp = N3.frac (-28206048702300000) (250486876625608961) := by simp only [q11EdgeS001G017082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-28206048702300000 : Int) * 250486876625608961 = (-28206048702300000 : Int) * 250486876625608961 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G017082S) = q11EdgeS001G017082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G017082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G017082C = q11EdgeS001G017082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G017082C = N3.frac (249513123374391039) (250486876625608961) := by simp only [q11LiteralS001G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250486876625608961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50097375325121792200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249513123374391039 : Int) * (50097375325121792200 : Int) = (57138505252735547931 : Int) * 200 * 250486876625608961 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G017082C) = N3.frac (57138505252735547931) (50097375325121792200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082Yp = N3.frac (57138505252735547931) (50097375325121792200) := by simp only [q11EdgeS001G017082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50097375325121792200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50097375325121792200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57138505252735547931 : Int) * 50097375325121792200 = (57138505252735547931 : Int) * 50097375325121792200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G017082C) = q11EdgeS001G017082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
