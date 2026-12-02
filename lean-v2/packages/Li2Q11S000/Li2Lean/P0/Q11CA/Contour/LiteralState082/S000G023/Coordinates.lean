/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G023.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G023082X : Rat := ((3007938991609330972481 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082Y : Rat := ((10320014385000000 : Rat) / 250081236205950769)
def q11EdgeS000G023082Xp : Rat := ((-11521462347900000 : Rat) / 250081236205950769)
def q11EdgeS000G023082Yp : Rat := ((57231396908837273899 : Rat) / 50016247241190153800)
theorem q11EdgeS000G023082X_exact : ellXq q11LiteralS000G023082C = q11EdgeS000G023082X := by
  have hBridge1 : q11LiteralS000G023082C = N3.frac (249918763794049231) (250081236205950769) := by simp only [q11LiteralS000G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2500812362059507690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249918763794049231 : Int) * (2500812362059507690000 : Int) = (3194711557579331319873 : Int) * 10000 * 250081236205950769 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G023082C) = N3.frac (3194711557579331319873) (2500812362059507690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500812362059507690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1250406181029753845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2500812362059507690000 + (3194711557579331319873 : Int) * 10000) * (1250406181029753845000 : Int) = (3007938991609330972481 : Int) * 10000 * 2500812362059507690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G023082C)) = N3.frac (3007938991609330972481) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G023082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G023082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G023082C = N3.frac (3007938991609330972481) (1250406181029753845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := by simp only [q11EdgeS000G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1250406181029753845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1250406181029753845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007938991609330972481 : Int) * 1250406181029753845000 = (3007938991609330972481 : Int) * 1250406181029753845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G023082C = q11EdgeS000G023082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G023082Y_exact : ellYq q11LiteralS000G023082S = q11EdgeS000G023082Y := by
  have hBridge1 : q11LiteralS000G023082S = N3.frac (9013113000000000) (250081236205950769) := by simp only [q11LiteralS000G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (9013113000000000 : Int) * (250081236205950769 : Int) = (10320014385000000 : Int) * 200 * 250081236205950769 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G023082S) = N3.frac (10320014385000000) (250081236205950769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G023082S = (((229 : Rat) / 200) * q11LiteralS000G023082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G023082S = N3.frac (10320014385000000) (250081236205950769) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := by simp only [q11EdgeS000G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10320014385000000 : Int) * 250081236205950769 = (10320014385000000 : Int) * 250081236205950769 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G023082S = q11EdgeS000G023082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G023082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G023082S = q11EdgeS000G023082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G023082S = N3.frac (9013113000000000) (250081236205950769) := by simp only [q11LiteralS000G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (9013113000000000 : Int) * (250081236205950769 : Int) = (-11521462347900000 : Int) * 10000 * 250081236205950769 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G023082S) = N3.frac (-11521462347900000) (250081236205950769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G023082Xp = N3.frac (-11521462347900000) (250081236205950769) := by simp only [q11EdgeS000G023082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-11521462347900000 : Int) * 250081236205950769 = (-11521462347900000 : Int) * 250081236205950769 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G023082S) = q11EdgeS000G023082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G023082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G023082C = q11EdgeS000G023082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G023082C = N3.frac (249918763794049231) (250081236205950769) := by simp only [q11LiteralS000G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250081236205950769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50016247241190153800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249918763794049231 : Int) * (50016247241190153800 : Int) = (57231396908837273899 : Int) * 200 * 250081236205950769 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G023082C) = N3.frac (57231396908837273899) (50016247241190153800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082Yp = N3.frac (57231396908837273899) (50016247241190153800) := by simp only [q11EdgeS000G023082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50016247241190153800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50016247241190153800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57231396908837273899 : Int) * 50016247241190153800 = (57231396908837273899 : Int) * 50016247241190153800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G023082C) = q11EdgeS000G023082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
