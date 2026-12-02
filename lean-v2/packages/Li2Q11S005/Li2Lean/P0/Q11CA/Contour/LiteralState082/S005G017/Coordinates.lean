/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G017082X : Rat := ((2513504851553949835681 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082Y : Rat := ((929108719135000000 : Rat) / 908448932684487569)
def q11EdgeS005G017082Xp : Rat := ((-1037274825912900000 : Rat) / 908448932684487569)
def q11EdgeS005G017082Yp : Rat := ((-93534805584747653301 : Rat) / 181689786536897513800)
theorem q11EdgeS005G017082X_exact : ellXq q11LiteralS005G017082C = q11EdgeS005G017082X := by
  have hBridge1 : q11LiteralS005G017082C = N3.frac (-408448932684487569) (908448932684487569) := by simp only [q11LiteralS005G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (9084489326844875690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-408448932684487569 : Int) * (9084489326844875690000 : Int) = (-5221202706505804594527 : Int) * 10000 * 908448932684487569 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G017082C) = N3.frac (-5221202706505804594527) (9084489326844875690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9084489326844875690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 9084489326844875690000 + (-5221202706505804594527 : Int) * 10000) * (4542244663422437845000 : Int) = (2513504851553949835681 : Int) * 10000 * 9084489326844875690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G017082C)) = N3.frac (2513504851553949835681) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G017082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G017082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G017082C = N3.frac (2513504851553949835681) (4542244663422437845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2513504851553949835681 : Int) * 4542244663422437845000 = (2513504851553949835681 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G017082C = q11EdgeS005G017082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G017082Y_exact : ellYq q11LiteralS005G017082S = q11EdgeS005G017082Y := by
  have hBridge1 : q11LiteralS005G017082S = N3.frac (811448663000000000) (908448932684487569) := by simp only [q11LiteralS005G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (811448663000000000 : Int) * (908448932684487569 : Int) = (929108719135000000 : Int) * 200 * 908448932684487569 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G017082S) = N3.frac (929108719135000000) (908448932684487569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G017082S = (((229 : Rat) / 200) * q11LiteralS005G017082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G017082S = N3.frac (929108719135000000) (908448932684487569) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929108719135000000 : Int) * 908448932684487569 = (929108719135000000 : Int) * 908448932684487569 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G017082S = q11EdgeS005G017082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G017082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G017082S = q11EdgeS005G017082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G017082S = N3.frac (811448663000000000) (908448932684487569) := by simp only [q11LiteralS005G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (811448663000000000 : Int) * (908448932684487569 : Int) = (-1037274825912900000 : Int) * 10000 * 908448932684487569 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G017082S) = N3.frac (-1037274825912900000) (908448932684487569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G017082Xp = N3.frac (-1037274825912900000) (908448932684487569) := by simp only [q11EdgeS005G017082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1037274825912900000 : Int) * 908448932684487569 = (-1037274825912900000 : Int) * 908448932684487569 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G017082S) = q11EdgeS005G017082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G017082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G017082C = q11EdgeS005G017082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G017082C = N3.frac (-408448932684487569) (908448932684487569) := by simp only [q11LiteralS005G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-408448932684487569 : Int) * (181689786536897513800 : Int) = (-93534805584747653301 : Int) * 200 * 908448932684487569 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G017082C) = N3.frac (-93534805584747653301) (181689786536897513800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082Yp = N3.frac (-93534805584747653301) (181689786536897513800) := by simp only [q11EdgeS005G017082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-93534805584747653301 : Int) * 181689786536897513800 = (-93534805584747653301 : Int) * 181689786536897513800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G017082C) = q11EdgeS005G017082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
