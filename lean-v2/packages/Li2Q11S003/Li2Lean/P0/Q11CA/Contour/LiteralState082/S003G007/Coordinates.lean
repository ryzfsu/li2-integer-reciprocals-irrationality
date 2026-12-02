/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G007.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G007082X : Rat := ((12024772049580654828041 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082Y : Rat := ((224658624870000000 : Rat) / 1009624434646265209)
def q11EdgeS003G007082Xp : Rat := ((-250813205389800000 : Rat) / 1009624434646265209)
def q11EdgeS003G007082Yp : Rat := ((226796004466005267139 : Rat) / 201924886929253041800)
theorem q11EdgeS003G007082X_exact : ellXq q11LiteralS003G007082C = q11EdgeS003G007082X := by
  have hBridge1 : q11LiteralS003G007082C = N3.frac (990375565353734791) (1009624434646265209) := by simp only [q11LiteralS003G007082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10096244346462652090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (990375565353734791 : Int) * (10096244346462652090000 : Int) = (12659970851916791833353 : Int) * 10000 * 1009624434646265209 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G007082C) = N3.frac (12659970851916791833353) (10096244346462652090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10096244346462652090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5048122173231326045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10096244346462652090000 + (12659970851916791833353 : Int) * 10000) * (5048122173231326045000 : Int) = (12024772049580654828041 : Int) * 10000 * 10096244346462652090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G007082C)) = N3.frac (12024772049580654828041) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G007082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G007082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G007082C = N3.frac (12024772049580654828041) (5048122173231326045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := by simp only [q11EdgeS003G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5048122173231326045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5048122173231326045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12024772049580654828041 : Int) * 5048122173231326045000 = (12024772049580654828041 : Int) * 5048122173231326045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G007082C = q11EdgeS003G007082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G007082Y_exact : ellYq q11LiteralS003G007082S = q11EdgeS003G007082Y := by
  have hBridge1 : q11LiteralS003G007082S = N3.frac (196208406000000000) (1009624434646265209) := by simp only [q11LiteralS003G007082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (196208406000000000 : Int) * (1009624434646265209 : Int) = (224658624870000000 : Int) * 200 * 1009624434646265209 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G007082S) = N3.frac (224658624870000000) (1009624434646265209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G007082S = (((229 : Rat) / 200) * q11LiteralS003G007082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G007082S = N3.frac (224658624870000000) (1009624434646265209) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := by simp only [q11EdgeS003G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (224658624870000000 : Int) * 1009624434646265209 = (224658624870000000 : Int) * 1009624434646265209 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G007082S = q11EdgeS003G007082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G007082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G007082S = q11EdgeS003G007082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G007082S = N3.frac (196208406000000000) (1009624434646265209) := by simp only [q11LiteralS003G007082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (196208406000000000 : Int) * (1009624434646265209 : Int) = (-250813205389800000 : Int) * 10000 * 1009624434646265209 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G007082S) = N3.frac (-250813205389800000) (1009624434646265209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G007082Xp = N3.frac (-250813205389800000) (1009624434646265209) := by simp only [q11EdgeS003G007082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-250813205389800000 : Int) * 1009624434646265209 = (-250813205389800000 : Int) * 1009624434646265209 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G007082S) = q11EdgeS003G007082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G007082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G007082C = q11EdgeS003G007082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G007082C = N3.frac (990375565353734791) (1009624434646265209) := by simp only [q11LiteralS003G007082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201924886929253041800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (990375565353734791 : Int) * (201924886929253041800 : Int) = (226796004466005267139 : Int) * 200 * 1009624434646265209 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G007082C) = N3.frac (226796004466005267139) (201924886929253041800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082Yp = N3.frac (226796004466005267139) (201924886929253041800) := by simp only [q11EdgeS003G007082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201924886929253041800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201924886929253041800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (226796004466005267139 : Int) * 201924886929253041800 = (226796004466005267139 : Int) * 201924886929253041800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G007082C) = q11EdgeS003G007082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
