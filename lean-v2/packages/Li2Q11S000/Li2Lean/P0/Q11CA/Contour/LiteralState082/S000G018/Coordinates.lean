/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G018.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G018082X : Rat := ((19250958041132261929 : Rat) / 8001610911236605000)
def q11EdgeS000G018082Y : Rat := ((51993167600000 : Rat) / 1600322182247321)
def q11EdgeS000G018082Xp : Rat := ((-58046171304000 : Rat) / 1600322182247321)
def q11EdgeS000G018082Yp : Rat := ((366326220265363491 : Rat) / 320064436449464200)
theorem q11EdgeS000G018082X_exact : ellXq q11LiteralS000G018082C = q11EdgeS000G018082X := by
  have hBridge1 : q11LiteralS000G018082C = N3.frac (1599677817752679) (1600322182247321) := by simp only [q11LiteralS000G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16003221822473210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (1599677817752679 : Int) * (16003221822473210000 : Int) = (20448681544332495657 : Int) * 10000 * 1600322182247321 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G018082C) = N3.frac (20448681544332495657) (16003221822473210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16003221822473210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8001610911236605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 16003221822473210000 + (20448681544332495657 : Int) * 10000) * (8001610911236605000 : Int) = (19250958041132261929 : Int) * 10000 * 16003221822473210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G018082C)) = N3.frac (19250958041132261929) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G018082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G018082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G018082C = N3.frac (19250958041132261929) (8001610911236605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := by simp only [q11EdgeS000G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (8001610911236605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8001610911236605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19250958041132261929 : Int) * 8001610911236605000 = (19250958041132261929 : Int) * 8001610911236605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G018082C = q11EdgeS000G018082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G018082Y_exact : ellYq q11LiteralS000G018082S = q11EdgeS000G018082Y := by
  have hBridge1 : q11LiteralS000G018082S = N3.frac (45408880000000) (1600322182247321) := by simp only [q11LiteralS000G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (45408880000000 : Int) * (1600322182247321 : Int) = (51993167600000 : Int) * 200 * 1600322182247321 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G018082S) = N3.frac (51993167600000) (1600322182247321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G018082S = (((229 : Rat) / 200) * q11LiteralS000G018082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G018082S = N3.frac (51993167600000) (1600322182247321) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := by simp only [q11EdgeS000G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51993167600000 : Int) * 1600322182247321 = (51993167600000 : Int) * 1600322182247321 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G018082S = q11EdgeS000G018082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G018082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G018082S = q11EdgeS000G018082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G018082S = N3.frac (45408880000000) (1600322182247321) := by simp only [q11LiteralS000G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (45408880000000 : Int) * (1600322182247321 : Int) = (-58046171304000 : Int) * 10000 * 1600322182247321 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G018082S) = N3.frac (-58046171304000) (1600322182247321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G018082Xp = N3.frac (-58046171304000) (1600322182247321) := by simp only [q11EdgeS000G018082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-58046171304000 : Int) * 1600322182247321 = (-58046171304000 : Int) * 1600322182247321 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G018082S) = q11EdgeS000G018082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G018082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G018082C = q11EdgeS000G018082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G018082C = N3.frac (1599677817752679) (1600322182247321) := by simp only [q11LiteralS000G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1600322182247321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (320064436449464200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1599677817752679 : Int) * (320064436449464200 : Int) = (366326220265363491 : Int) * 200 * 1600322182247321 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G018082C) = N3.frac (366326220265363491) (320064436449464200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082Yp = N3.frac (366326220265363491) (320064436449464200) := by simp only [q11EdgeS000G018082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (320064436449464200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (320064436449464200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (366326220265363491 : Int) * 320064436449464200 = (366326220265363491 : Int) * 320064436449464200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G018082C) = q11EdgeS000G018082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
