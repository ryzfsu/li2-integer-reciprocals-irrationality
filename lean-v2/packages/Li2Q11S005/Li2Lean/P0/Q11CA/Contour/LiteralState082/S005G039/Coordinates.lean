/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G039082X : Rat := ((-4974246344408377713539599 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082Y : Rat := ((186596620074030000000 : Rat) / 6640518434631661402849)
def q11EdgeS005G039082Xp : Rat := ((-208320051913216200000 : Rat) / 6640518434631661402849)
def q11EdgeS005G039082Yp : Rat := ((-1520220721530650461252421 : Rat) / 1328103686926332280569800)
theorem q11EdgeS005G039082X_exact : ellXq q11LiteralS005G039082C = q11EdgeS005G039082X := by
  have hBridge1 : q11LiteralS005G039082C = N3.frac (-6638518434631661402849) (6640518434631661402849) := by simp only [q11LiteralS005G039082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (66405184346316614028490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-6638518434631661402849 : Int) * (66405184346316614028490000 : Int) = (-84860181149896527712618767 : Int) * 10000 * 6640518434631661402849 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G039082C) = N3.frac (-84860181149896527712618767) (66405184346316614028490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66405184346316614028490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 66405184346316614028490000 + (-84860181149896527712618767 : Int) * 10000) * (33202592173158307014245000 : Int) = (-4974246344408377713539599 : Int) * 10000 * 66405184346316614028490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G039082C)) = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G039082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G039082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G039082C = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-4974246344408377713539599 : Int) * 33202592173158307014245000 = (-4974246344408377713539599 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G039082C = q11EdgeS005G039082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G039082Y_exact : ellYq q11LiteralS005G039082S = q11EdgeS005G039082Y := by
  have hBridge1 : q11LiteralS005G039082S = N3.frac (162966480414000000000) (6640518434631661402849) := by simp only [q11LiteralS005G039082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (162966480414000000000 : Int) * (6640518434631661402849 : Int) = (186596620074030000000 : Int) * 200 * 6640518434631661402849 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G039082S) = N3.frac (186596620074030000000) (6640518434631661402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G039082S = (((229 : Rat) / 200) * q11LiteralS005G039082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G039082S = N3.frac (186596620074030000000) (6640518434631661402849) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186596620074030000000 : Int) * 6640518434631661402849 = (186596620074030000000 : Int) * 6640518434631661402849 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G039082S = q11EdgeS005G039082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G039082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G039082S = q11EdgeS005G039082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G039082S = N3.frac (162966480414000000000) (6640518434631661402849) := by simp only [q11LiteralS005G039082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (162966480414000000000 : Int) * (6640518434631661402849 : Int) = (-208320051913216200000 : Int) * 10000 * 6640518434631661402849 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G039082S) = N3.frac (-208320051913216200000) (6640518434631661402849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G039082Xp = N3.frac (-208320051913216200000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-208320051913216200000 : Int) * 6640518434631661402849 = (-208320051913216200000 : Int) * 6640518434631661402849 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G039082S) = q11EdgeS005G039082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G039082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G039082C = q11EdgeS005G039082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G039082C = N3.frac (-6638518434631661402849) (6640518434631661402849) := by simp only [q11LiteralS005G039082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-6638518434631661402849 : Int) * (1328103686926332280569800 : Int) = (-1520220721530650461252421 : Int) * 200 * 6640518434631661402849 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G039082C) = N3.frac (-1520220721530650461252421) (1328103686926332280569800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082Yp = N3.frac (-1520220721530650461252421) (1328103686926332280569800) := by simp only [q11EdgeS005G039082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1520220721530650461252421 : Int) * 1328103686926332280569800 = (-1520220721530650461252421 : Int) * 1328103686926332280569800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G039082C) = q11EdgeS005G039082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
