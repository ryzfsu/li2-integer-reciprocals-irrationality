/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G004082F00U : Rat := ((3637011382241961430941 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082F00LogArgument : Rat := ((13303023641381017486214018274987016312145481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082F00AtanArgument : Rat := ((1212337127413987143647 : Rat) / 91391615725000000000)
theorem q11EdgeS003G004082F00U_exact : q11EdgeS003G004082X + frequencyEdge 0 = q11EdgeS003G004082F00U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 2 + (1 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (3637011382241961430941 : Int) * 1261467645059924045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G004082X + frequencyEdge 0) = N3.frac (3637011382241961430941) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082F00U = N3.frac (3637011382241961430941) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3637011382241961430941 : Int) * 1261467645059924045000 = (3637011382241961430941 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X + frequencyEdge 0) = q11EdgeS003G004082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082F00LogArgument_exact : q11EdgeS003G004082F00U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082F00LogArgument := by
  have hBridge1 : q11EdgeS003G004082F00U = N3.frac (3637011382241961430941) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3637011382241961430941 : Int) * (3637011382241961430941 : Int) * (1591300619533030512853638941169162025000000 : Int) = (13227851794557582880733393274987016312145481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082F00U * q11EdgeS003G004082F00U) = N3.frac (13227851794557582880733393274987016312145481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00U ^ 2) = (q11EdgeS003G004082F00U * q11EdgeS003G004082F00U) := pow_two q11EdgeS003G004082F00U
  have hBridge8 : (q11EdgeS003G004082F00U ^ 2) = N3.frac (13227851794557582880733393274987016312145481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13227851794557582880733393274987016312145481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (13303023641381017486214018274987016312145481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082F00U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (13303023641381017486214018274987016312145481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082F00LogArgument = N3.frac (13303023641381017486214018274987016312145481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13303023641381017486214018274987016312145481 : Int) * 1591300619533030512853638941169162025000000 = (13303023641381017486214018274987016312145481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082F00U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082F00AtanArgument_exact : q11EdgeS003G004082F00U / q11EdgeS003G004082Y = q11EdgeS003G004082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G004082F00U = N3.frac (3637011382241961430941) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3637011382241961430941 : Int) * 252293529011984809 * (91391615725000000000 : Int) = (1212337127413987143647 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082F00U / q11EdgeS003G004082Y) = N3.frac (1212337127413987143647) (91391615725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082F00AtanArgument = N3.frac (1212337127413987143647) (91391615725000000000) := rfl
  have hInt10 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212337127413987143647 : Int) * 91391615725000000000 = (1212337127413987143647 : Int) * 91391615725000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082F00U / q11EdgeS003G004082Y) = q11EdgeS003G004082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082F00LogK : Int := 3
def q11EdgeS003G004082F00LogDown : Rat := ((1148968098699 : Rat) / 1099511627776)
def q11EdgeS003G004082F00LogUp : Rat := ((287242024675 : Rat) / 274877906944)
def q11EdgeS003G004082F00LogY : Rat := ((49456470923 : Rat) / 2248479726475)
theorem q11EdgeS003G004082F00LogK_exact : logRed q11EdgeS003G004082F00LogArgument = q11EdgeS003G004082F00LogK := by
  have hBridge1 : q11EdgeS003G004082F00LogArgument = N3.frac (13303023641381017486214018274987016312145481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-46201484500081209283640727545072595947079 : Int) * 13303023641381017486214018274987016312145481 + (386237165389805439805999589189169334095745 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082F00LogArgument.num = (13303023641381017486214018274987016312145481 : Int) ∧ q11EdgeS003G004082F00LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (-46201484500081209283640727545072595947079) (386237165389805439805999589189169334095745) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13303023641381017486214018274987016312145481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13303023641381017486214018274987016312145481 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13303023641381017486214018274987016312145481 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12730404956264244102829111529353296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13303023641381017486214018274987016312145481 : Int) * 1 * (12730404956264244102829111529353296200000000 : Int) = (13303023641381017486214018274987016312145481 : Int) * 1591300619533030512853638941169162025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082F00LogArgument / pow2z (3 : Int)) = N3.frac (13303023641381017486214018274987016312145481) (12730404956264244102829111529353296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (12730404956264244102829111529353296200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12730404956264244102829111529353296199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13303023641381017486214018274987016312145481 : Int) * 3 ≤ (4 : Int) * 12730404956264244102829111529353296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11012548900913923952674391292452135863563557 rfl
  have hBridge42 : (q11EdgeS003G004082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12730404956264244102829111529353296200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12730404956264244102829111529353296199999999 rfl
  have hInt45 : (2 : Int) * 12730404956264244102829111529353296200000000 ≤ (13303023641381017486214018274987016312145481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14448261011614564252983831766254456536436443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G004082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13303023641381017486214018274987016312145481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G004082F00LogDown_exact : rdn (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK) = q11EdgeS003G004082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogArgument = N3.frac (13303023641381017486214018274987016312145481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12730404956264244102829111529353296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13303023641381017486214018274987016312145481 : Int) * 1 * (12730404956264244102829111529353296200000000 : Int) = (13303023641381017486214018274987016312145481 : Int) * 1591300619533030512853638941169162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK) = N3.frac (13303023641381017486214018274987016312145481) (12730404956264244102829111529353296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12730404956264244102829111529353296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1148968098699 : Int) * 12730404956264244102829111529353296200000000 ≤ (13303023641381017486214018274987016312145481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10198612230307552252309026669960689432480256 rfl
  have hInt18 : (13303023641381017486214018274987016312145481 : Int) * 1099511627776 < ((1148968098699 : Int)+1) * 12730404956264244102829111529353296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531792725956691850520084859392606767519743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK)) = N3.frac (1148968098699) 1099511627776 := root129_rdn_cert (1148968098699 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F00LogDown = N3.frac (1148968098699) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148968098699 : Int) * 1099511627776 = (1148968098699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK)) = q11EdgeS003G004082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F00LogUp_exact : rup (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK) = q11EdgeS003G004082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogArgument = N3.frac (13303023641381017486214018274987016312145481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12730404956264244102829111529353296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13303023641381017486214018274987016312145481 : Int) * 1 * (12730404956264244102829111529353296200000000 : Int) = (13303023641381017486214018274987016312145481 : Int) * 1591300619533030512853638941169162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK) = N3.frac (13303023641381017486214018274987016312145481) (12730404956264244102829111529353296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12730404956264244102829111529353296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1148968098700 : Int)-1) * 12730404956264244102829111529353296200000000 < (13303023641381017486214018274987016312145481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10198612230307552252309026669960689432480255 rfl
  have hInt18 : (13303023641381017486214018274987016312145481 : Int) * 1099511627776 ≤ (1148968098700 : Int) * 12730404956264244102829111529353296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2531792725956691850520084859392606767519744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK)) = N3.frac (1148968098700) 1099511627776 := root129_rup_cert (1148968098700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F00LogUp = N3.frac (287242024675) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148968098700 : Int) * 274877906944 = (287242024675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082F00LogArgument / pow2z q11EdgeS003G004082F00LogK)) = q11EdgeS003G004082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F00LogY_exact : logCoordinate q11EdgeS003G004082F00LogDown = q11EdgeS003G004082F00LogY := by
  have hBridge1 : q11EdgeS003G004082F00LogDown = N3.frac (1148968098699) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1148968098699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (49456470923 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082F00LogDown - (1 : Rat)) = N3.frac (49456470923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1148968098699 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2248479726475 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082F00LogDown + (1 : Rat)) = N3.frac (2248479726475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49456470923 : Int) * 1099511627776 * (2248479726475 : Int) = (49456470923 : Int) * 1099511627776 * (2248479726475 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082F00LogDown - (1 : Rat)) / (q11EdgeS003G004082F00LogDown + (1 : Rat))) = N3.frac (49456470923) (2248479726475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082F00LogDown = ((q11EdgeS003G004082F00LogDown - (1 : Rat)) / (q11EdgeS003G004082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082F00LogDown = N3.frac (49456470923) (2248479726475) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt23 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49456470923 : Int) * 2248479726475 = (49456470923 : Int) * 2248479726475 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082F00LogDown = q11EdgeS003G004082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082F00LogH0 : Rat := ((2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012 : Rat) / 2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125)
def q11EdgeS003G004082F00LogH1 : Rat := ((150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903 : Rat) / 452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125)
def q11EdgeS003G004082F00LogH2 : Rat := ((17916253467781884315847579258172137664545495232173789119387188097507243115232 : Rat) / 89550309487994851843657023498364978202603174118580253713699170788870361328125)
def q11EdgeS003G004082F00LogH3 : Rat := ((2531363734843858756208137147458027303676553427835583 : Rat) / 17712878308974222444556434336292196012807993426953125)
def q11EdgeS003G004082F00LogH4 : Rat := ((55634285366705416875429236 : Rat) / 500510446956539990776636875)
def q11EdgeS003G004082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F00LogP1 : Rat := ((2445942516157544471929 : Rat) / 5055661080369090815925625)
def q11EdgeS003G004082F00LogP2 : Rat := ((5982634792347099700128639527363387468981041 : Rat) / 25559708959558762546257481004750643597125531640625)
def q11EdgeS003G004082F00LogP3 : Rat := ((14633180797245133624939876481947735559870020404328389972057698089 : Rat) / 129221225812402383612780697688838352384708764961876267985135888584228515625)
def q11EdgeS003G004082F00LogP4 : Rat := ((35791919058602024748685209625890667280534088640891376986962347025027661034950817443681 : Rat) / 653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625)
def q11EdgeS003G004082F00LogP5 : Rat := ((87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649 : Rat) / 3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625)
def q11EdgeS003G004082F00LogP6 : Rat := ((214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921 : Rat) / 16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625)
theorem q11EdgeS003G004082F00LogH6_exact : hsum (q11EdgeS003G004082F00LogY ^ 2) 6 0 = q11EdgeS003G004082F00LogH6 := by
  have hBridge1 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt2 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge6 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge8 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082F00LogH5_exact : hsum (q11EdgeS003G004082F00LogY ^ 2) 5 1 = q11EdgeS003G004082F00LogH5 := by
  have hBridge1 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt2 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge6 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge8 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445942516157544471929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5055661080369090815925625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH6)) = q11EdgeS003G004082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 5 0 q11EdgeS003G004082F00LogH6 q11EdgeS003G004082F00LogH5 q11EdgeS003G004082F00LogH6_exact hBridge32
theorem q11EdgeS003G004082F00LogH4_exact : hsum (q11EdgeS003G004082F00LogY ^ 2) 4 2 = q11EdgeS003G004082F00LogH4 := by
  have hBridge1 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt2 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge6 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge8 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogH4 = N3.frac (55634285366705416875429236) (500510446956539990776636875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55612271884059998975181875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445942516157544471929 : Int) * (1 : Int) * (55612271884059998975181875 : Int) = (2445942516157544471929 : Int) * 5055661080369090815925625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH5) = N3.frac (2445942516157544471929) (55612271884059998975181875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55612271884059998975181875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500510446956539990776636875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55612271884059998975181875 + (2445942516157544471929 : Int) * 9) * (500510446956539990776636875 : Int) = (55634285366705416875429236 : Int) * 9 * 55612271884059998975181875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH5)) = N3.frac (55634285366705416875429236) (500510446956539990776636875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500510446956539990776636875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500510446956539990776636875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55634285366705416875429236 : Int) * 500510446956539990776636875 = (55634285366705416875429236 : Int) * 500510446956539990776636875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH5)) = q11EdgeS003G004082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 4 1 q11EdgeS003G004082F00LogH5 q11EdgeS003G004082F00LogH4 q11EdgeS003G004082F00LogH5_exact hBridge32
theorem q11EdgeS003G004082F00LogH3_exact : hsum (q11EdgeS003G004082F00LogY ^ 2) 3 3 = q11EdgeS003G004082F00LogH3 := by
  have hBridge1 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt2 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge6 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge8 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogH3 = N3.frac (2531363734843858756208137147458027303676553427835583) (17712878308974222444556434336292196012807993426953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F00LogH4 = N3.frac (55634285366705416875429236) (500510446956539990776636875) := rfl
  have hInt19 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500510446956539990776636875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2530411186996317492079490619470313716115427632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445942516157544471929 : Int) * (55634285366705416875429236 : Int) * (2530411186996317492079490619470313716115427632421875 : Int) = (136078263934466304092361141101941080160827916244 : Int) * 5055661080369090815925625 * 500510446956539990776636875 := rfl
  have hBridge23 : ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH4) = N3.frac (136078263934466304092361141101941080160827916244) (2530411186996317492079490619470313716115427632421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2530411186996317492079490619470313716115427632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17712878308974222444556434336292196012807993426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2530411186996317492079490619470313716115427632421875 + (136078263934466304092361141101941080160827916244 : Int) * 7) * (17712878308974222444556434336292196012807993426953125 : Int) = (2531363734843858756208137147458027303676553427835583 : Int) * 7 * 2530411186996317492079490619470313716115427632421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH4)) = N3.frac (2531363734843858756208137147458027303676553427835583) (17712878308974222444556434336292196012807993426953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17712878308974222444556434336292196012807993426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17712878308974222444556434336292196012807993426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2531363734843858756208137147458027303676553427835583 : Int) * 17712878308974222444556434336292196012807993426953125 = (2531363734843858756208137147458027303676553427835583 : Int) * 17712878308974222444556434336292196012807993426953125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH4)) = q11EdgeS003G004082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 3 2 q11EdgeS003G004082F00LogH4 q11EdgeS003G004082F00LogH3 q11EdgeS003G004082F00LogH4_exact hBridge32
theorem q11EdgeS003G004082F00LogH2_exact : hsum (q11EdgeS003G004082F00LogY ^ 2) 2 4 = q11EdgeS003G004082F00LogH2 := by
  have hBridge1 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt2 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge6 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge8 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogH2 = N3.frac (17916253467781884315847579258172137664545495232173789119387188097507243115232) (89550309487994851843657023498364978202603174118580253713699170788870361328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F00LogH3 = N3.frac (2531363734843858756208137147458027303676553427835583) (17712878308974222444556434336292196012807993426953125) := rfl
  have hInt19 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17712878308974222444556434336292196012807993426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445942516157544471929 : Int) * (2531363734843858756208137147458027303676553427835583 : Int) * (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) = (6191570182913947116174558499142024024860408457738376647353939733170849607 : Int) * 5055661080369090815925625 * 17712878308974222444556434336292196012807993426953125 := rfl
  have hBridge23 : ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH3) = N3.frac (6191570182913947116174558499142024024860408457738376647353939733170849607) (89550309487994851843657023498364978202603174118580253713699170788870361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89550309487994851843657023498364978202603174118580253713699170788870361328125 + (6191570182913947116174558499142024024860408457738376647353939733170849607 : Int) * 5) * (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) = (17916253467781884315847579258172137664545495232173789119387188097507243115232 : Int) * 5 * 89550309487994851843657023498364978202603174118580253713699170788870361328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH3)) = N3.frac (17916253467781884315847579258172137664545495232173789119387188097507243115232) (89550309487994851843657023498364978202603174118580253713699170788870361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17916253467781884315847579258172137664545495232173789119387188097507243115232 : Int) * 89550309487994851843657023498364978202603174118580253713699170788870361328125 = (17916253467781884315847579258172137664545495232173789119387188097507243115232 : Int) * 89550309487994851843657023498364978202603174118580253713699170788870361328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH3)) = q11EdgeS003G004082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 2 3 q11EdgeS003G004082F00LogH3 q11EdgeS003G004082F00LogH2 q11EdgeS003G004082F00LogH3_exact hBridge32
theorem q11EdgeS003G004082F00LogH1_exact : hsum (q11EdgeS003G004082F00LogY ^ 2) 1 5 = q11EdgeS003G004082F00LogH1 := by
  have hBridge1 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt2 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge6 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge8 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogH1 = N3.frac (150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903) (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F00LogH2 = N3.frac (17916253467781884315847579258172137664545495232173789119387188097507243115232) (89550309487994851843657023498364978202603174118580253713699170788870361328125) := rfl
  have hInt19 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89550309487994851843657023498364978202603174118580253713699170788870361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445942516157544471929 : Int) * (17916253467781884315847579258172137664545495232173789119387188097507243115232 : Int) * (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) = (43822126087102753754252978662735746280598475590791073300075930090950980038404208781553846336322528 : Int) * 5055661080369090815925625 * 89550309487994851843657023498364978202603174118580253713699170788870361328125 := rfl
  have hBridge23 : ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH2) = N3.frac (43822126087102753754252978662735746280598475590791073300075930090950980038404208781553846336322528) (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 + (43822126087102753754252978662735746280598475590791073300075930090950980038404208781553846336322528 : Int) * 3) * (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) = (150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903 : Int) * 3 * 452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH2)) = N3.frac (150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903) (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903 : Int) * 452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 = (150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903 : Int) * 452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH2)) = q11EdgeS003G004082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 1 4 q11EdgeS003G004082F00LogH2 q11EdgeS003G004082F00LogH1 q11EdgeS003G004082F00LogH2_exact hBridge32
theorem q11EdgeS003G004082F00LogH0_exact : hsum (q11EdgeS003G004082F00LogY ^ 2) 0 6 = q11EdgeS003G004082F00LogH0 := by
  have hBridge1 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt2 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge6 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge8 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F00LogH0 = N3.frac (2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012) (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F00LogH1 = N3.frac (150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903) (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125) := rfl
  have hInt19 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445942516157544471929 : Int) * (150955826930574601587640691769307443098020576950157330127524281301814828942428344684911642805076556903 : Int) * (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) = (369229275151212454371354360681864756746487082418166294228747787386862053195372470443404349946648249823690646385700654675887 : Int) * 5055661080369090815925625 * 452736014413462496501659316371934122055219935423699617162672616115171633887169821428390266876220703125 := rfl
  have hBridge23 : ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH1) = N3.frac (369229275151212454371354360681864756746487082418166294228747787386862053195372470443404349946648249823690646385700654675887) (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 + (369229275151212454371354360681864756746487082418166294228747787386862053195372470443404349946648249823690646385700654675887 : Int) * 1) * (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) = (2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012 : Int) * 1 * 2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH1)) = N3.frac (2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012) (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012 : Int) * 2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 = (2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012 : Int) * 2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F00LogY ^ 2) * q11EdgeS003G004082F00LogH1)) = q11EdgeS003G004082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 0 5 q11EdgeS003G004082F00LogH1 q11EdgeS003G004082F00LogH0 q11EdgeS003G004082F00LogH1_exact hBridge32
theorem q11EdgeS003G004082F00LogP0_exact : (q11EdgeS003G004082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F00LogP0 := by
  have hBridge1 : q11EdgeS003G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082F00LogP1_exact : (q11EdgeS003G004082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F00LogP1 := by
  have hBridge1 : q11EdgeS003G004082F00LogP1 = N3.frac (2445942516157544471929) (5055661080369090815925625) := rfl
  have hBridge2 : q11EdgeS003G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt4 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge8 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge10 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2445942516157544471929 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 1 * 5055661080369090815925625 := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogP0 * (q11EdgeS003G004082F00LogY ^ 2)) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2445942516157544471929 : Int) * 5055661080369090815925625 = (2445942516157544471929 : Int) * 5055661080369090815925625 := rfl
  have hBridge19 : (q11EdgeS003G004082F00LogP0 * (q11EdgeS003G004082F00LogY ^ 2)) = q11EdgeS003G004082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 0 q11EdgeS003G004082F00LogP0 q11EdgeS003G004082F00LogP1 q11EdgeS003G004082F00LogP0_exact hBridge19
theorem q11EdgeS003G004082F00LogP2_exact : (q11EdgeS003G004082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F00LogP2 := by
  have hBridge1 : q11EdgeS003G004082F00LogP2 = N3.frac (5982634792347099700128639527363387468981041) (25559708959558762546257481004750643597125531640625) := rfl
  have hBridge2 : q11EdgeS003G004082F00LogP1 = N3.frac (2445942516157544471929) (5055661080369090815925625) := rfl
  have hBridge3 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt4 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge8 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge10 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge9.trans hBridge8
  have hInt11 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25559708959558762546257481004750643597125531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2445942516157544471929 : Int) * (2445942516157544471929 : Int) * (25559708959558762546257481004750643597125531640625 : Int) = (5982634792347099700128639527363387468981041 : Int) * 5055661080369090815925625 * 5055661080369090815925625 := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogP1 * (q11EdgeS003G004082F00LogY ^ 2)) = N3.frac (5982634792347099700128639527363387468981041) (25559708959558762546257481004750643597125531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25559708959558762546257481004750643597125531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25559708959558762546257481004750643597125531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5982634792347099700128639527363387468981041 : Int) * 25559708959558762546257481004750643597125531640625 = (5982634792347099700128639527363387468981041 : Int) * 25559708959558762546257481004750643597125531640625 := rfl
  have hBridge19 : (q11EdgeS003G004082F00LogP1 * (q11EdgeS003G004082F00LogY ^ 2)) = q11EdgeS003G004082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 1 q11EdgeS003G004082F00LogP1 q11EdgeS003G004082F00LogP2 q11EdgeS003G004082F00LogP1_exact hBridge19
theorem q11EdgeS003G004082F00LogP3_exact : (q11EdgeS003G004082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F00LogP3 := by
  have hBridge1 : q11EdgeS003G004082F00LogP3 = N3.frac (14633180797245133624939876481947735559870020404328389972057698089) (129221225812402383612780697688838352384708764961876267985135888584228515625) := rfl
  have hBridge2 : q11EdgeS003G004082F00LogP2 = N3.frac (5982634792347099700128639527363387468981041) (25559708959558762546257481004750643597125531640625) := rfl
  have hBridge3 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt4 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge8 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge10 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge9.trans hBridge8
  have hInt11 : (25559708959558762546257481004750643597125531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129221225812402383612780697688838352384708764961876267985135888584228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5982634792347099700128639527363387468981041 : Int) * (2445942516157544471929 : Int) * (129221225812402383612780697688838352384708764961876267985135888584228515625 : Int) = (14633180797245133624939876481947735559870020404328389972057698089 : Int) * 25559708959558762546257481004750643597125531640625 * 5055661080369090815925625 := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogP2 * (q11EdgeS003G004082F00LogY ^ 2)) = N3.frac (14633180797245133624939876481947735559870020404328389972057698089) (129221225812402383612780697688838352384708764961876267985135888584228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129221225812402383612780697688838352384708764961876267985135888584228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129221225812402383612780697688838352384708764961876267985135888584228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14633180797245133624939876481947735559870020404328389972057698089 : Int) * 129221225812402383612780697688838352384708764961876267985135888584228515625 = (14633180797245133624939876481947735559870020404328389972057698089 : Int) * 129221225812402383612780697688838352384708764961876267985135888584228515625 := rfl
  have hBridge19 : (q11EdgeS003G004082F00LogP2 * (q11EdgeS003G004082F00LogY ^ 2)) = q11EdgeS003G004082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 2 q11EdgeS003G004082F00LogP2 q11EdgeS003G004082F00LogP3 q11EdgeS003G004082F00LogP2_exact hBridge19
theorem q11EdgeS003G004082F00LogP4_exact : (q11EdgeS003G004082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F00LogP4 := by
  have hBridge1 : q11EdgeS003G004082F00LogP4 = N3.frac (35791919058602024748685209625890667280534088640891376986962347025027661034950817443681) (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625) := rfl
  have hBridge2 : q11EdgeS003G004082F00LogP3 = N3.frac (14633180797245133624939876481947735559870020404328389972057698089) (129221225812402383612780697688838352384708764961876267985135888584228515625) := rfl
  have hBridge3 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt4 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge8 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge10 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge9.trans hBridge8
  have hInt11 : (129221225812402383612780697688838352384708764961876267985135888584228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14633180797245133624939876481947735559870020404328389972057698089 : Int) * (2445942516157544471929 : Int) * (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 : Int) = (35791919058602024748685209625890667280534088640891376986962347025027661034950817443681 : Int) * 129221225812402383612780697688838352384708764961876267985135888584228515625 * 5055661080369090815925625 := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogP3 * (q11EdgeS003G004082F00LogY ^ 2)) = N3.frac (35791919058602024748685209625890667280534088640891376986962347025027661034950817443681) (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35791919058602024748685209625890667280534088640891376986962347025027661034950817443681 : Int) * 653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 = (35791919058602024748685209625890667280534088640891376986962347025027661034950817443681 : Int) * 653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 := rfl
  have hBridge19 : (q11EdgeS003G004082F00LogP3 * (q11EdgeS003G004082F00LogY ^ 2)) = q11EdgeS003G004082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 3 q11EdgeS003G004082F00LogP3 q11EdgeS003G004082F00LogP4 q11EdgeS003G004082F00LogP3_exact hBridge19
theorem q11EdgeS003G004082F00LogP5_exact : (q11EdgeS003G004082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F00LogP5 := by
  have hBridge1 : q11EdgeS003G004082F00LogP5 = N3.frac (87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649) (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625) := rfl
  have hBridge2 : q11EdgeS003G004082F00LogP4 = N3.frac (35791919058602024748685209625890667280534088640891376986962347025027661034950817443681) (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625) := rfl
  have hBridge3 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt4 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge8 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge10 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge9.trans hBridge8
  have hInt11 : (653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35791919058602024748685209625890667280534088640891376986962347025027661034950817443681 : Int) * (2445942516157544471929 : Int) * (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 : Int) = (87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649 : Int) * 653298722097348479800374193898894837020519387335785883351619936674129341828527880849048004150390625 * 5055661080369090815925625 := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogP4 * (q11EdgeS003G004082F00LogY ^ 2)) = N3.frac (87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649) (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649 : Int) * 3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 = (87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649 : Int) * 3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 := rfl
  have hBridge19 : (q11EdgeS003G004082F00LogP4 * (q11EdgeS003G004082F00LogY ^ 2)) = q11EdgeS003G004082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 4 q11EdgeS003G004082F00LogP4 q11EdgeS003G004082F00LogP5 q11EdgeS003G004082F00LogP4_exact hBridge19
theorem q11EdgeS003G004082F00LogP6_exact : (q11EdgeS003G004082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F00LogP6 := by
  have hBridge1 : q11EdgeS003G004082F00LogP6 = N3.frac (214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921) (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625) := rfl
  have hBridge2 : q11EdgeS003G004082F00LogP5 = N3.frac (87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649) (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625) := rfl
  have hBridge3 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hInt4 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge8 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge10 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge9.trans hBridge8
  have hInt11 : (3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87544976560304206843906336118340237756632039417070056606207691582921918281287193358823129588047604842930649 : Int) * (2445942516157544471929 : Int) * (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 : Int) = (214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921 : Int) * 3302856923162427238905996470920905417683915514161837787586389017049891498643150432978305267457637489146266117191314697265625 * 5055661080369090815925625 := rfl
  have hBridge15 : (q11EdgeS003G004082F00LogP5 * (q11EdgeS003G004082F00LogY ^ 2)) = N3.frac (214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921) (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921 : Int) * 16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 = (214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921 : Int) * 16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 := rfl
  have hBridge19 : (q11EdgeS003G004082F00LogP5 * (q11EdgeS003G004082F00LogY ^ 2)) = q11EdgeS003G004082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00LogY ^ 2) 5 q11EdgeS003G004082F00LogP5 q11EdgeS003G004082F00LogP6 q11EdgeS003G004082F00LogP5_exact hBridge19
def q11EdgeS003G004082F00LogPositive : QI := ⟨((2334746607261 : Rat) / 1099511627776), ((2334746607263 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082F00LogPositive_exact : logPos q11EdgeS003G004082F00LogArgument q11EdgeS003G004082F00LogK = q11EdgeS003G004082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082F00LogArgument q11EdgeS003G004082F00LogK q11EdgeS003G004082F00LogDown q11EdgeS003G004082F00LogUp q11EdgeS003G004082F00LogY q11EdgeS003G004082F00LogH0 q11EdgeS003G004082F00LogP6 q11EdgeS003G004082F00LogPositive
    q11EdgeS003G004082F00LogDown_exact q11EdgeS003G004082F00LogUp_exact q11EdgeS003G004082F00LogY_exact q11EdgeS003G004082F00LogH0_exact q11EdgeS003G004082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F00LogDown = N3.frac (1148968098699) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082F00LogUp = N3.frac (287242024675) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082F00LogY = N3.frac (49456470923) (2248479726475) := rfl
  have hBridge7 : q11EdgeS003G004082F00LogH0 = N3.frac (2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012) (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125) := rfl
  have hBridge8 : q11EdgeS003G004082F00LogP6 = N3.frac (214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921) (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1148968098699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148968098698 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2248479726475 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2248479726474 rfl
  have hInt15 : (0 : Int) * 2248479726475 ≤ (49456470923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49456470923 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G004082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49456470923 : Int) * (2289249077026713289016226908708869319211699938396571753091596336602961670612898622524408954698089428228186109859966785859754012 : Int) * (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 : Int) = (113218180413476233072488721385730370957800243284710942149657669576857694458350324313625184325786884050820981751321930946618691850410593076 : Int) * 2248479726475 * 2288879847751562076561855554348187454454953451314153586797367588815574808559703250053965550348142779978362419213581085205078125 := rfl
  have hBridge21 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0) = N3.frac (113218180413476233072488721385730370957800243284710942149657669576857694458350324313625184325786884050820981751321930946618691850410593076) (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (113218180413476233072488721385730370957800243284710942149657669576857694458350324313625184325786884050820981751321930946618691850410593076 : Int) * (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 : Int) = (226436360826952466144977442771460741915600486569421884299315339153715388916700648627250368651573768101641963502643861893237383700821186152 : Int) * 1 * 5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) = N3.frac (226436360826952466144977442771460741915600486569421884299315339153715388916700648627250368651573768101641963502643861893237383700821186152) (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37545395983375353664477882644100301215578949487517967438697833375086608132980828898715007071483982553729412582989539654037424781669744872917203605175018310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49456470923 : Int) * (214129980244863724515398492124455206337795858587320409871174677425307188106207525173123418543689507881151671643665656085474251921 : Int) * (37545395983375353664477882644100301215578949487517967438697833375086608132980828898715007071483982553729412582989539654037424781669744872917203605175018310546875 : Int) = (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083 : Int) * 2248479726475 * 16698125200459888066724527723140408937397399171503226990730625139952701175257693135396144030951700090635976248040873345289843161635458469390869140625 := rfl
  have hBridge31 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) = N3.frac (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083) (37545395983375353664477882644100301215578949487517967438697833375086608132980828898715007071483982553729412582989539654037424781669744872917203605175018310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2248479726475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49456470923 : Int) * (49456470923 : Int) * (5055661080369090815925625 : Int) = (2445942516157544471929 : Int) * 2248479726475 * 2248479726475 := rfl
  have hBridge36 : (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) = N3.frac (2445942516157544471929) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G004082F00LogY ^ 2) = (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogY) := pow_two q11EdgeS003G004082F00LogY
  have hBridge38 : (q11EdgeS003G004082F00LogY ^ 2) = N3.frac (2445942516157544471929) (5055661080369090815925625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5055661080369090815925625 - (2445942516157544471929 : Int) * 1) * (5055661080369090815925625 : Int) = (5053215137852933271453696 : Int) * 1 * 5055661080369090815925625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2)) = N3.frac (5053215137852933271453696) (5055661080369090815925625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37545395983375353664477882644100301215578949487517967438697833375086608132980828898715007071483982553729412582989539654037424781669744872917203605175018310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5055661080369090815925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37527231419164691801346700930005469722533316485326383244818863625442562551282643638931169516109933226766046728518528702496804859770474332160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5053215137852933271453696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083 : Int) * 5055661080369090815925625 * (37527231419164691801346700930005469722533316485326383244818863625442562551282643638931169516109933226766046728518528702496804859770474332160000000000000000000000 : Int) = (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083 : Int) * 37545395983375353664477882644100301215578949487517967438697833375086608132980828898715007071483982553729412582989539654037424781669744872917203605175018310546875 * (5053215137852933271453696 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))) = N3.frac (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083) (37527231419164691801346700930005469722533316485326383244818863625442562551282643638931169516109933226766046728518528702496804859770474332160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37527231419164691801346700930005469722533316485326383244818863625442562551282643638931169516109933226766046728518528702496804859770474332160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083 : Int) * (18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 : Int) = (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083 : Int) * 1 * 37527231419164691801346700930005469722533316485326383244818863625442562551282643638931169516109933226766046728518528702496804859770474332160000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2)))) = N3.frac (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083) (18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G004082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G004082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G004082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G004082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((287242024675 : Int) * 1099511627776 - (1148968098699 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G004082F00LogUp - q11EdgeS003G004082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1148968098699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1148968098699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1148968098699 : Int) = (1 : Int) * 1099511627776 * (1148968098699 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G004082F00LogUp - q11EdgeS003G004082F00LogDown) / q11EdgeS003G004082F00LogDown) = N3.frac (1) (1148968098699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((226436360826952466144977442771460741915600486569421884299315339153715388916700648627250368651573768101641963502643861893237383700821186152 : Int) * 18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 - (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083 : Int) * 5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375) * (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 : Int) = (190705274381847524250800709432361072076380576703988996049639764818166861003556864228001268118105477023533376970747354844775504168552346424031082454189603150267459 : Int) * 5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 * 18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) = N3.frac (190705274381847524250800709432361072076380576703988996049639764818166861003556864228001268118105477023533376970747354844775504168552346424031082454189603150267459) (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G004082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((190705274381847524250800709432361072076380576703988996049639764818166861003556864228001268118105477023533376970747354844775504168552346424031082454189603150267459 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000) * (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 : Int) = (9203826771443506869933003442003346501426052401968249503456345006093347909357816268482163630350066153170349922857452323655550918232990589975128309476827618314191939 : Int) * 4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) + ((q11EdgeS003G004082F00LogK : Rat) * L2.lo)) = N3.frac (9203826771443506869933003442003346501426052401968249503456345006093347909357816268482163630350066153170349922857452323655550918232990589975128309476827618314191939) (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((226436360826952466144977442771460741915600486569421884299315339153715388916700648627250368651573768101641963502643861893237383700821186152 : Int) * 18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 + (10590113141722667211593287791511163409461166196133631707278192609938609452917543904528368890296339151664356988397794137324975342796113393083 : Int) * 5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375) * (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 : Int) = (38141054876369504851138668340767388865627335132733430708962164720156119770463877842758581137070676461485096679612852706568887419438425463095044212512281507574361 : Int) * 5146499934006571941661783985259272024504900256419705286138285247350073914770222052388508989635864918949994438771772083067147731781005859375 * 18763615709582345900673350465002734861266658242663191622409431812721281275641321819465584758054966613383023364259264351248402429885237166080000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) = N3.frac (38141054876369504851138668340767388865627335132733430708962164720156119770463877842758581137070676461485096679612852706568887419438425463095044212512281507574361) (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1148968098699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38141054876369504851138668340767388865627335132733430708962164720156119770463877842758581137070676461485096679612852706568887419438425463095044212512281507574361 : Int) * 1148968098699 + (1 : Int) * 866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000) * (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 : Int) = (38141054877123989720443820673175148468305269875808118954485438047223332818643516050830970942115297937212048539685434399118233911333523314999044212512281507574361 : Int) * 866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 * 1148968098699 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) + ((q11EdgeS003G004082F00LogUp - q11EdgeS003G004082F00LogDown) / q11EdgeS003G004082F00LogDown)) = N3.frac (38141054877123989720443820673175148468305269875808118954485438047223332818643516050830970942115297937212048539685434399118233911333523314999044212512281507574361) (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G004082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (173375809156540876122221758296625270118103922162207890591063149949544638986925813611862003164427891507659135885755602605535238452139591414579200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38141054877123989720443820673175148468305269875808118954485438047223332818643516050830970942115297937212048539685434399118233911333523314999044212512281507574361 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000) * (173375809156540876122221758296625270118103922162207890591063149949544638986925813611862003164427891507659135885755602605535238452139591414579200000000000000000000 : Int) = (368153070857891171771897000864944069496014592260621919897519609026938532169672268830181322594662264074150657552898569306777640752501501212860303638764395682315589 : Int) * 866879045782704380611108791483126350590519610811039452955315749747723194934629068059310015822139457538295679428778013027676192260697957072896000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) + ((q11EdgeS003G004082F00LogUp - q11EdgeS003G004082F00LogDown) / q11EdgeS003G004082F00LogDown)) + ((q11EdgeS003G004082F00LogK : Rat) * L2.hi)) = N3.frac (368153070857891171771897000864944069496014592260621919897519609026938532169672268830181322594662264074150657552898569306777640752501501212860303638764395682315589) (173375809156540876122221758296625270118103922162207890591063149949544638986925813611862003164427891507659135885755602605535238452139591414579200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2334746607261 : Int) * 4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 ≤ (9203826771443506869933003442003346501426052401968249503456345006093347909357816268482163630350066153170349922857452323655550918232990589975128309476827618314191939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4066237460331922768714625369293155721182181053385303012669368258596281522636373201905152291939944067541751577429138966568456668955142607836541565190407851987697664 rfl
  have hInt114 : (9203826771443506869933003442003346501426052401968249503456345006093347909357816268482163630350066153170349922857452323655550918232990589975128309476827618314191939 : Int) * 1099511627776 < ((2334746607261 : Int)+1) * 4334395228913521903055543957415631752952598054055197264776578748738615974673145340296550079110697287691478397143890065138380961303489785364480000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268157768581599134340918588122476031770417000669894252107210490142334452036772138391397787170753220149726819714751098569924292348347177527938434809592148012302335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) + ((q11EdgeS003G004082F00LogK : Rat) * L2.lo))) = N3.frac (2334746607261) 1099511627776 := root129_rdn_cert (2334746607261 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (173375809156540876122221758296625270118103922162207890591063149949544638986925813611862003164427891507659135885755602605535238452139591414579200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2334746607263 : Int)-1) * 173375809156540876122221758296625270118103922162207890591063149949544638986925813611862003164427891507659135885755602605535238452139591414579200000000000000000000 < (368153070857891171771897000864944069496014592260621919897519609026938532169672268830181322594662264074150657552898569306777640752501501212860303638764395682315589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155186667400216563785084154343229968575134980017687223798176583226841216335943316610546198379565453821728348934910415344803722419980235357306190015759438330200063 rfl
  have hInt118 : (368153070857891171771897000864944069496014592260621919897519609026938532169672268830181322594662264074150657552898569306777640752501501212860303638764395682315589 : Int) * 1099511627776 ≤ (2334746607263 : Int) * 173375809156540876122221758296625270118103922162207890591063149949544638986925813611862003164427891507659135885755602605535238452139591414579200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18189141756324312337137603953395301542968942144520666792886566722703422650982497001315804784862437685930786950845187260731516032159356057273009984240561669799936 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) + ((q11EdgeS003G004082F00LogUp - q11EdgeS003G004082F00LogDown) / q11EdgeS003G004082F00LogDown)) + ((q11EdgeS003G004082F00LogK : Rat) * L2.hi))) = N3.frac (2334746607263) 1099511627776 := root129_rup_cert (2334746607263 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G004082F00LogPositive.lo = N3.frac (2334746607261) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G004082F00LogPositive.hi = N3.frac (2334746607263) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2334746607261 : Int) * 1099511627776 = (2334746607261 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) + ((q11EdgeS003G004082F00LogK : Rat) * L2.lo))) = q11EdgeS003G004082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2334746607263 : Int) * 1099511627776 = (2334746607263 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F00LogY * q11EdgeS003G004082F00LogP6) / ((1 : Rat) - (q11EdgeS003G004082F00LogY ^ 2))))) + ((q11EdgeS003G004082F00LogUp - q11EdgeS003G004082F00LogDown) / q11EdgeS003G004082F00LogDown)) + ((q11EdgeS003G004082F00LogK : Rat) * L2.hi))) = q11EdgeS003G004082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G004082F00LogValue : QI := ⟨((2334746607261 : Rat) / 1099511627776), ((2334746607263 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082F00LogValue_exact : logI q11EdgeS003G004082F00LogArgument = q11EdgeS003G004082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082F00LogArgument q11EdgeS003G004082F00LogK q11EdgeS003G004082F00LogPositive q11EdgeS003G004082F00LogValue q11EdgeS003G004082F00LogK_exact q11EdgeS003G004082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F00LogArgument = N3.frac (13303023641381017486214018274987016312145481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (13303023641381017486214018274987016312145481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13303023641381017486214018274987016312145480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F00LogPositive.lo = N3.frac (2334746607261) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G004082F00LogPositive.hi = N3.frac (2334746607263) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082F00LogValue.lo = N3.frac (2334746607261) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G004082F00LogValue.hi = N3.frac (2334746607263) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2334746607261 : Int) * 1099511627776 = (2334746607261 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G004082F00LogPositive.lo = q11EdgeS003G004082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2334746607263 : Int) * 1099511627776 = (2334746607263 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082F00LogPositive.hi = q11EdgeS003G004082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082F00AtanMagnitude : Rat := ((1212337127413987143647 : Rat) / 91391615725000000000)
def q11EdgeS003G004082F00AtanReduced : Rat := ((91391615725000000000 : Rat) / 1212337127413987143647)
def q11EdgeS003G004082F00AtanRatio : Rat := ((91391615725000000000 : Rat) / 1212337127413987143647)
def q11EdgeS003G004082F00AtanDown : Rat := ((82886304393 : Rat) / 1099511627776)
def q11EdgeS003G004082F00AtanUp : Rat := ((41443152197 : Rat) / 549755813888)
def q11EdgeS003G004082F00AtanIndex : Nat := 0
theorem q11EdgeS003G004082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082F00AtanArgument = q11EdgeS003G004082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082F00AtanArgument = N3.frac (1212337127413987143647) (91391615725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (0 : Int) * 91391615725000000000 ≤ (1212337127413987143647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1212337127413987143647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082F00AtanMagnitude = N3.frac (1212337127413987143647) (91391615725000000000) := rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1212337127413987143647 : Int) * 91391615725000000000 = (1212337127413987143647 : Int) * 91391615725000000000 := rfl
  have hBridge11 : q11EdgeS003G004082F00AtanArgument = q11EdgeS003G004082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082F00AtanMagnitude = q11EdgeS003G004082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G004082F00AtanMagnitude = N3.frac (1212337127413987143647) (91391615725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (1 : Int) * 91391615725000000000 < (1212337127413987143647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120945511688987143646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91391615725000000000 * (1212337127413987143647 : Int) = (91391615725000000000 : Int) * 1 * (1212337127413987143647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082F00AtanMagnitude) = N3.frac (91391615725000000000) (1212337127413987143647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082F00AtanReduced = N3.frac (91391615725000000000) (1212337127413987143647) := rfl
  have hInt14 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91391615725000000000 : Int) * 1212337127413987143647 = (91391615725000000000 : Int) * 1212337127413987143647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082F00AtanMagnitude) = q11EdgeS003G004082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082F00AtanIndex_exact : atIdx q11EdgeS003G004082F00AtanReduced = q11EdgeS003G004082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G004082F00AtanReduced = N3.frac (91391615725000000000) (1212337127413987143647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1212337127413987143647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212337127413987143646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91391615725000000000 : Int) * 8 < (1 : Int) * 1212337127413987143647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481204201613987143646 rfl
  have hBridge13 : q11EdgeS003G004082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082F00AtanIndex]
theorem q11EdgeS003G004082F00AtanRatio_exact : (q11EdgeS003G004082F00AtanReduced - (q11EdgeS003G004082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082F00AtanReduced * ((q11EdgeS003G004082F00AtanIndex : Rat) / 4)) = q11EdgeS003G004082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G004082F00AtanReduced = N3.frac (91391615725000000000) (1212337127413987143647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91391615725000000000 : Int) * 1 - (0 : Int) * 1212337127413987143647) * (1212337127413987143647 : Int) = (91391615725000000000 : Int) * 1212337127413987143647 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082F00AtanReduced - ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (91391615725000000000) (1212337127413987143647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91391615725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1212337127413987143647 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082F00AtanReduced * ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082F00AtanReduced * ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91391615725000000000 : Int) * 1 * (1212337127413987143647 : Int) = (91391615725000000000 : Int) * 1212337127413987143647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F00AtanReduced - ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F00AtanReduced * ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91391615725000000000) (1212337127413987143647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082F00AtanRatio = N3.frac (91391615725000000000) (1212337127413987143647) := rfl
  have hInt35 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1212337127413987143647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91391615725000000000 : Int) * 1212337127413987143647 = (91391615725000000000 : Int) * 1212337127413987143647 := rfl
  have hBridge38 : ((q11EdgeS003G004082F00AtanReduced - ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F00AtanReduced * ((q11EdgeS003G004082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082F00AtanDown_exact : rdn q11EdgeS003G004082F00AtanRatio = q11EdgeS003G004082F00AtanDown := by
  have hBridge1 : q11EdgeS003G004082F00AtanRatio = N3.frac (91391615725000000000) (1212337127413987143647) := rfl
  have hInt2 : 0 < (1212337127413987143647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82886304393 : Int) * 1212337127413987143647 ≤ (91391615725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1102465063486141858729 rfl
  have hInt4 : (91391615725000000000 : Int) * 1099511627776 < ((82886304393 : Int)+1) * 1212337127413987143647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109872063927845284917 rfl
  have hBridge5 : (rdn q11EdgeS003G004082F00AtanRatio) = N3.frac (82886304393) 1099511627776 := root129_rdn_cert (82886304393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82886304393 : Int) * 1099511627776 = (82886304393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082F00AtanRatio) = q11EdgeS003G004082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082F00AtanUp_exact : rup q11EdgeS003G004082F00AtanRatio = q11EdgeS003G004082F00AtanUp := by
  have hBridge1 : q11EdgeS003G004082F00AtanRatio = N3.frac (91391615725000000000) (1212337127413987143647) := rfl
  have hInt2 : 0 < (1212337127413987143647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82886304394 : Int)-1) * 1212337127413987143647 < (91391615725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102465063486141858728 rfl
  have hInt4 : (91391615725000000000 : Int) * 1099511627776 ≤ (82886304394 : Int) * 1212337127413987143647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109872063927845284918 rfl
  have hBridge5 : (rup q11EdgeS003G004082F00AtanRatio) = N3.frac (82886304394) 1099511627776 := root129_rup_cert (82886304394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F00AtanUp = N3.frac (41443152197) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82886304394 : Int) * 549755813888 = (41443152197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082F00AtanRatio) = q11EdgeS003G004082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082F00AtanH0 : Rat := ((992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G004082F00AtanH1 : Rat := ((819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G004082F00AtanH2 : Rat := ((135497413929587205069346748680851811426802552219991726996127443294121433357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G004082F00AtanH3 : Rat := ((16005790330031585163182331477413018890630681332071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G004082F00AtanH4 : Rat := ((13236352760657559461881895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F00AtanP1 : Rat := ((6870139455929051098449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082F00AtanP2 : Rat := ((47198816143913118240194264354119293490205601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082F00AtanP3 : Rat := ((324262449063438583698033659370208349105130170627146783631902212849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082F00AtanP4 : Rat := ((2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082F00AtanP5 : Rat := ((15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082F00AtanP6 : Rat := ((105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082F00AtanH6_exact : hsum (-q11EdgeS003G004082F00AtanDown ^ 2) 6 0 = q11EdgeS003G004082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge8 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (-6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082F00AtanH5_exact : hsum (-q11EdgeS003G004082F00AtanDown ^ 2) 5 1 = q11EdgeS003G004082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge8 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (-6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6870139455929051098449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH6)) = q11EdgeS003G004082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F00AtanDown ^ 2) 5 0 q11EdgeS003G004082F00AtanH6 q11EdgeS003G004082F00AtanH5 q11EdgeS003G004082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e24f4abcef3ed313 : q11EdgeS003G004082F00AtanH4 = N3.frac (13236352760657559461881895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanH4_exact : hsum (-q11EdgeS003G004082F00AtanDown ^ 2) 4 2 = q11EdgeS003G004082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge8 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (-6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F00AtanH4 = N3.frac (13236352760657559461881895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e24f4abcef3ed313
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6870139455929051098449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6870139455929051098449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH5) = N3.frac (-6870139455929051098449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6870139455929051098449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236352760657559461881895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH5)) = N3.frac (13236352760657559461881895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236352760657559461881895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236352760657559461881895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH5)) = q11EdgeS003G004082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F00AtanDown ^ 2) 4 1 q11EdgeS003G004082F00AtanH5 q11EdgeS003G004082F00AtanH4 q11EdgeS003G004082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_becb0877d7f6d42b : q11EdgeS003G004082F00AtanH3 = N3.frac (16005790330031585163182331477413018890630681332071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanH3_exact : hsum (-q11EdgeS003G004082F00AtanDown ^ 2) 3 3 = q11EdgeS003G004082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge8 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (-6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F00AtanH3 = N3.frac (16005790330031585163182331477413018890630681332071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_becb0877d7f6d42b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F00AtanH4 = N3.frac (13236352760657559461881895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e24f4abcef3ed313
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6870139455929051098449 : Int) * (13236352760657559461881895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10103954372620991008314526066584903654939520095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH4) = N3.frac (-10103954372620991008314526066584903654939520095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10103954372620991008314526066584903654939520095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16005790330031585163182331477413018890630681332071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH4)) = N3.frac (16005790330031585163182331477413018890630681332071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16005790330031585163182331477413018890630681332071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16005790330031585163182331477413018890630681332071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH4)) = q11EdgeS003G004082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F00AtanDown ^ 2) 3 2 q11EdgeS003G004082F00AtanH4 q11EdgeS003G004082F00AtanH3 q11EdgeS003G004082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4aaa80e4835262eb : q11EdgeS003G004082F00AtanH2 = N3.frac (135497413929587205069346748680851811426802552219991726996127443294121433357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanH2_exact : hsum (-q11EdgeS003G004082F00AtanDown ^ 2) 2 4 = q11EdgeS003G004082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge8 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (-6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F00AtanH2 = N3.frac (135497413929587205069346748680851811426802552219991726996127443294121433357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4aaa80e4835262eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F00AtanH3 = N3.frac (16005790330031585163182331477413018890630681332071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_becb0877d7f6d42b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6870139455929051098449 : Int) * (16005790330031585163182331477413018890630681332071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-109962011669677661713431775270582858382741567886186555847246841082057879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH3) = N3.frac (-109962011669677661713431775270582858382741567886186555847246841082057879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-109962011669677661713431775270582858382741567886186555847246841082057879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135497413929587205069346748680851811426802552219991726996127443294121433357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH3)) = N3.frac (135497413929587205069346748680851811426802552219991726996127443294121433357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135497413929587205069346748680851811426802552219991726996127443294121433357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135497413929587205069346748680851811426802552219991726996127443294121433357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH3)) = q11EdgeS003G004082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F00AtanDown ^ 2) 2 3 q11EdgeS003G004082F00AtanH3 q11EdgeS003G004082F00AtanH2 q11EdgeS003G004082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d74f5c4dc3182e9a : q11EdgeS003G004082F00AtanH1 = N3.frac (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanH1_exact : hsum (-q11EdgeS003G004082F00AtanDown ^ 2) 1 5 = q11EdgeS003G004082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge8 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (-6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F00AtanH1 = N3.frac (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d74f5c4dc3182e9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F00AtanH2 = N3.frac (135497413929587205069346748680851811426802552219991726996127443294121433357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4aaa80e4835262eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6870139455929051098449 : Int) * (135497413929587205069346748680851811426802552219991726996127443294121433357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-930886129614007670658376935599101650772308175640325324509503777846663557228676277079715199563293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH2) = N3.frac (-930886129614007670658376935599101650772308175640325324509503777846663557228676277079715199563293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-930886129614007670658376935599101650772308175640325324509503777846663557228676277079715199563293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH2)) = N3.frac (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH2)) = q11EdgeS003G004082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F00AtanDown ^ 2) 1 4 q11EdgeS003G004082F00AtanH2 q11EdgeS003G004082F00AtanH1 q11EdgeS003G004082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b5e3311b7734529 : q11EdgeS003G004082F00AtanH0 = N3.frac (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanH0_exact : hsum (-q11EdgeS003G004082F00AtanDown ^ 2) 0 6 = q11EdgeS003G004082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge8 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (-6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F00AtanH0 = N3.frac (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b5e3311b7734529
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F00AtanH1 = N3.frac (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d74f5c4dc3182e9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6870139455929051098449 : Int) * (819562350440708358710108226068480259169724316580390340456082507678014603753860582927601257871891881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1876835880118887478415663937046135908199713656763184979437244199982660367572407547788400154535535050672940038388271597523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH1) = N3.frac (-1876835880118887478415663937046135908199713656763184979437244199982660367572407547788400154535535050672940038388271597523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1876835880118887478415663937046135908199713656763184979437244199982660367572407547788400154535535050672940038388271597523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH1)) = N3.frac (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F00AtanDown ^ 2)) * q11EdgeS003G004082F00AtanH1)) = q11EdgeS003G004082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F00AtanDown ^ 2) 0 5 q11EdgeS003G004082F00AtanH1 q11EdgeS003G004082F00AtanH0 q11EdgeS003G004082F00AtanH1_exact hBridge33
theorem q11EdgeS003G004082F00AtanP0_exact : (q11EdgeS003G004082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_704776c99c37de2b : q11EdgeS003G004082F00AtanP1 = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanP1_exact : (q11EdgeS003G004082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G004082F00AtanP1 = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_704776c99c37de2b
  have hBridge2 : q11EdgeS003G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge10 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6870139455929051098449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00AtanP0 * (q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6870139455929051098449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6870139455929051098449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F00AtanP0 * (q11EdgeS003G004082F00AtanDown ^ 2)) = q11EdgeS003G004082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00AtanDown ^ 2) 0 q11EdgeS003G004082F00AtanP0 q11EdgeS003G004082F00AtanP1 q11EdgeS003G004082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e55b7c06a6b71b8f : q11EdgeS003G004082F00AtanP2 = N3.frac (47198816143913118240194264354119293490205601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanP2_exact : (q11EdgeS003G004082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G004082F00AtanP2 = N3.frac (47198816143913118240194264354119293490205601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e55b7c06a6b71b8f
  have hBridge2 : q11EdgeS003G004082F00AtanP1 = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_704776c99c37de2b
  have hBridge3 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge10 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6870139455929051098449 : Int) * (6870139455929051098449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47198816143913118240194264354119293490205601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00AtanP1 * (q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (47198816143913118240194264354119293490205601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47198816143913118240194264354119293490205601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47198816143913118240194264354119293490205601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F00AtanP1 * (q11EdgeS003G004082F00AtanDown ^ 2)) = q11EdgeS003G004082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00AtanDown ^ 2) 1 q11EdgeS003G004082F00AtanP1 q11EdgeS003G004082F00AtanP2 q11EdgeS003G004082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_affc09738546bf6c : q11EdgeS003G004082F00AtanP3 = N3.frac (324262449063438583698033659370208349105130170627146783631902212849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanP3_exact : (q11EdgeS003G004082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G004082F00AtanP3 = N3.frac (324262449063438583698033659370208349105130170627146783631902212849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_affc09738546bf6c
  have hBridge2 : q11EdgeS003G004082F00AtanP2 = N3.frac (47198816143913118240194264354119293490205601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e55b7c06a6b71b8f
  have hBridge3 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge10 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47198816143913118240194264354119293490205601 : Int) * (6870139455929051098449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (324262449063438583698033659370208349105130170627146783631902212849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00AtanP2 * (q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (324262449063438583698033659370208349105130170627146783631902212849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324262449063438583698033659370208349105130170627146783631902212849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (324262449063438583698033659370208349105130170627146783631902212849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F00AtanP2 * (q11EdgeS003G004082F00AtanDown ^ 2)) = q11EdgeS003G004082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00AtanDown ^ 2) 2 q11EdgeS003G004082F00AtanP2 q11EdgeS003G004082F00AtanP3 q11EdgeS003G004082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e0b54a92bee2e849 : q11EdgeS003G004082F00AtanP4 = N3.frac (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanP4_exact : (q11EdgeS003G004082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G004082F00AtanP4 = N3.frac (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0b54a92bee2e849
  have hBridge2 : q11EdgeS003G004082F00AtanP3 = N3.frac (324262449063438583698033659370208349105130170627146783631902212849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_affc09738546bf6c
  have hBridge3 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge10 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324262449063438583698033659370208349105130170627146783631902212849 : Int) * (6870139455929051098449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00AtanP3 * (q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F00AtanP3 * (q11EdgeS003G004082F00AtanDown ^ 2)) = q11EdgeS003G004082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00AtanDown ^ 2) 3 q11EdgeS003G004082F00AtanP3 q11EdgeS003G004082F00AtanP4 q11EdgeS003G004082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2627d3d30c01ce01 : q11EdgeS003G004082F00AtanP5 = N3.frac (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanP5_exact : (q11EdgeS003G004082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G004082F00AtanP5 = N3.frac (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2627d3d30c01ce01
  have hBridge2 : q11EdgeS003G004082F00AtanP4 = N3.frac (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0b54a92bee2e849
  have hBridge3 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge10 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2227728245386913596321331376627005826516835896418555263508161103747698941821717251771201 : Int) * (6870139455929051098449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00AtanP4 * (q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F00AtanP4 * (q11EdgeS003G004082F00AtanDown ^ 2)) = q11EdgeS003G004082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00AtanDown ^ 2) 4 q11EdgeS003G004082F00AtanP4 q11EdgeS003G004082F00AtanP5 q11EdgeS003G004082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_595c9d129502bc74 : q11EdgeS003G004082F00AtanP6 = N3.frac (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanP6_exact : (q11EdgeS003G004082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G004082F00AtanP6 = N3.frac (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_595c9d129502bc74
  have hBridge2 : q11EdgeS003G004082F00AtanP5 = N3.frac (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2627d3d30c01ce01
  have hBridge3 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82886304393 : Int) * (82886304393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870139455929051098449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F00AtanDown ^ 2) = (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanDown) := pow_two q11EdgeS003G004082F00AtanDown
  have hBridge10 : (q11EdgeS003G004082F00AtanDown ^ 2) = N3.frac (6870139455929051098449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15304803715720230212185697042366843428293648601428799231084871665981282584383985219703117980716982779873967249 : Int) * (6870139455929051098449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F00AtanP5 * (q11EdgeS003G004082F00AtanDown ^ 2)) = N3.frac (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F00AtanP5 * (q11EdgeS003G004082F00AtanDown ^ 2)) = q11EdgeS003G004082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F00AtanDown ^ 2) 5 q11EdgeS003G004082F00AtanP5 q11EdgeS003G004082F00AtanP6 q11EdgeS003G004082F00AtanP5_exact hBridge19
def q11EdgeS003G004082F00AtanSeries : QI := ⟨((1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Rat) / (5005 * 2 ^ 520)), ((1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G004082F00AtanShifted : QI := ⟨((1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Rat) / (5005 * 2 ^ 520)), ((1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G004082F00AtanPositive : QI := ⟨((490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923 : Rat) / (95462799072265625 * 2 ^ 520)), ((490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G004082F00AtanValue : QI := ⟨((1644378998629 : Rat) / 1099511627776), ((1644378998631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e8cbd9241a47565 : q11EdgeS003G004082F00AtanSeries.lo = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2554cc1a04deb864 : q11EdgeS003G004082F00AtanSeries.hi = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanSeries_exact : atser q11EdgeS003G004082F00AtanRatio = q11EdgeS003G004082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082F00AtanRatio q11EdgeS003G004082F00AtanDown q11EdgeS003G004082F00AtanUp q11EdgeS003G004082F00AtanH0 q11EdgeS003G004082F00AtanP6 q11EdgeS003G004082F00AtanSeries
    q11EdgeS003G004082F00AtanDown_exact q11EdgeS003G004082F00AtanUp_exact q11EdgeS003G004082F00AtanH0_exact q11EdgeS003G004082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F00AtanDown = N3.frac (82886304393) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082F00AtanUp = N3.frac (41443152197) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G004082F00AtanH0 = N3.frac (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b5e3311b7734529
  have hBridge7 : q11EdgeS003G004082F00AtanP6 = N3.frac (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_595c9d129502bc74
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82886304393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82886304393 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (82886304393 : Int) * (992289367183340919539113217284113435708737016582487867460366608068166674108911452384625060858317530052149781171119513352237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (82247198534295740495611459397100574995295412046042777975549386539710992643649666676235758507478656641750411926177752004295543809477141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanH0) = N3.frac (82247198534295740495611459397100574995295412046042777975549386539710992643649666676235758507478656641750411926177752004295543809477141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82886304393 : Int) * (105146135872619102026056195645243535802905304960454574169637277802572077381706890938515049228213034942223077976963636137462900696801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8715174623685643564678016849575216751175202760706730662273750626343891364182507812235411817741045337671447209307982586781844777899779487346793 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanP6) = N3.frac (8715174623685643564678016849575216751175202760706730662273750626343891364182507812235411817741045337671447209307982586781844777899779487346793) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8715174623685643564678016849575216751175202760706730662273750626343891364182507812235411817741045337671447209307982586781844777899779487346793 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8715174623685643564678016849575216751175202760706730662273750626343891364182507812235411817741045337671447209307982586781844777899779487346793 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanP6) / (13 : Rat)) = N3.frac (8715174623685643564678016849575216751175202760706730662273750626343891364182507812235411817741045337671447209307982586781844777899779487346793) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((82247198534295740495611459397100574995295412046042777975549386539710992643649666676235758507478656641750411926177752004295543809477141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8715174623685643564678016849575216751175202760706730662273750626343891364182507812235411817741045337671447209307982586781844777899779487346793 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanH0) - ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanP6) / (13 : Rat))) = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((82247198534295740495611459397100574995295412046042777975549386539710992643649666676235758507478656641750411926177752004295543809477141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8715174623685643564678016849575216751175202760706730662273750626343891364182507812235411817741045337671447209307982586781844777899779487346793 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1292599904688051225852900853140279225913990610090985498720150046764831930381365111614158870649382531548115665814835413041894601797736527055391778783969854311913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanH0) + ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanP6) / (13 : Rat))) = N3.frac (1292599904688051225852900853140279225913990610090985498720150046764831930381365111614158870649382531548115665814835413041894601797736527055391778783969854311913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41443152197 : Int) * 1099511627776 - (82886304393 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G004082F00AtanUp - q11EdgeS003G004082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1292599904688051225852900853140279225913990610090985498720150046764831930381365111614158870649382531548115665814835413041894601797736527055391778783969854311913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanH0) + ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F00AtanUp - q11EdgeS003G004082F00AtanDown)) = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082F00AtanSeries.lo = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e8cbd9241a47565
  have hBridge52 : q11EdgeS003G004082F00AtanSeries.hi = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2554cc1a04deb864
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanH0) - ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanP6) / (13 : Rat))) = q11EdgeS003G004082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanH0) + ((q11EdgeS003G004082F00AtanDown * q11EdgeS003G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F00AtanUp - q11EdgeS003G004082F00AtanDown)) = q11EdgeS003G004082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_107c8e95dd98480f : q11EdgeS003G004082F00AtanShifted.lo = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ac587382f112329 : q11EdgeS003G004082F00AtanShifted.hi = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanShifted_exact : atanS q11EdgeS003G004082F00AtanReduced = q11EdgeS003G004082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082F00AtanReduced q11EdgeS003G004082F00AtanRatio q11EdgeS003G004082F00AtanIndex q11EdgeS003G004082F00AtanSeries q11EdgeS003G004082F00AtanShifted
    q11EdgeS003G004082F00AtanIndex_exact q11EdgeS003G004082F00AtanRatio_exact q11EdgeS003G004082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F00AtanSeries.lo = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e8cbd9241a47565
  have hBridge5 : q11EdgeS003G004082F00AtanSeries.hi = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2554cc1a04deb864
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082F00AtanSeries.lo) = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082F00AtanSeries.hi) = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082F00AtanShifted.lo = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_107c8e95dd98480f
  have hBridge17 : q11EdgeS003G004082F00AtanShifted.hi = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ac587382f112329
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082F00AtanSeries.lo) = q11EdgeS003G004082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082F00AtanSeries.hi) = q11EdgeS003G004082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e1f566c809cbfe3a : q11EdgeS003G004082F00AtanPositive.lo = N3.frac (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c5fd365d22ea939 : q11EdgeS003G004082F00AtanPositive.hi = N3.frac (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F00AtanPositive_exact : atanP q11EdgeS003G004082F00AtanMagnitude = q11EdgeS003G004082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082F00AtanMagnitude q11EdgeS003G004082F00AtanReduced q11EdgeS003G004082F00AtanShifted q11EdgeS003G004082F00AtanPositive
    q11EdgeS003G004082F00AtanReduced_exact q11EdgeS003G004082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F00AtanMagnitude = N3.frac (1212337127413987143647) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (1 : Int) * 91391615725000000000 < (1212337127413987143647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120945511688987143646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS003G004082F00AtanShifted.lo = N3.frac (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_107c8e95dd98480f
  have hBridge24 : q11EdgeS003G004082F00AtanShifted.hi = N3.frac (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ac587382f112329
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1292599904703675577347232394258344120049105407451257232424188227374882010964290097166951797578084663593948443130490346832157241945328244173666616651927836642793 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F00AtanShifted.hi) = N3.frac (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1292599904688044515168440615194734423841016437174087093814024302582221979593382826817808450118367110281016005209925406027543434651144705034912795953764597281303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F00AtanShifted.lo) = N3.frac (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082F00AtanPositive.lo = N3.frac (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f566c809cbfe3a
  have hBridge46 : q11EdgeS003G004082F00AtanPositive.hi = N3.frac (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c5fd365d22ea939
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F00AtanShifted.hi) = q11EdgeS003G004082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F00AtanShifted.lo) = q11EdgeS003G004082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082F00AtanValue_exact : atanI q11EdgeS003G004082F00AtanArgument = q11EdgeS003G004082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082F00AtanArgument q11EdgeS003G004082F00AtanMagnitude q11EdgeS003G004082F00AtanPositive q11EdgeS003G004082F00AtanValue
    q11EdgeS003G004082F00AtanMagnitude_exact q11EdgeS003G004082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F00AtanArgument = N3.frac (1212337127413987143647) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (0 : Int) * 91391615725000000000 ≤ (1212337127413987143647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1212337127413987143647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F00AtanPositive.lo = N3.frac (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f566c809cbfe3a
  have hBridge10 : q11EdgeS003G004082F00AtanPositive.hi = N3.frac (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c5fd365d22ea939
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1644378998629 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2530356548528387741232043207651178975332087942199158740178027971205576636850648514693681919506053204724336106784244140977510398455926396028528932762843128901416527748661248 rfl
  have hInt13 : (490042790689020919995431399813759662719918189061384250072520994320671768086719865430947727042199895270409902798972309836819097562982953853973797476440283260169244198122124923 : Int) * 1099511627776 < ((1644378998629 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 325136043301875413447088245444791496161553780866711626687099437975217416383257274429121654322316952926079420974384518967045136981787201448609656678933694471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G004082F00AtanPositive.lo) = N3.frac (1644378998629) 1099511627776 := root129_rdn_cert (1644378998629 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1644378998631 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2671091603265040356079602454410124262992460690540051548753683013934353162989186990157952606655818289804545611218365596732604144703914127954598450820079807319828135344603135 rfl
  have hInt17 : (490042790689319058847830988585312586881195960134261677578800896473414213847560386182561390840379154087417272134611145570686117738735010803111357549778023087653276495809513861 : Int) * 1099511627776 ≤ (1644378998631 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 324995308247138760832240686198032550873893408118370733878523782932488639857118735953657383635167187840999211469950397511290043235539213716683587160876457792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G004082F00AtanPositive.hi) = N3.frac (1644378998631) 1099511627776 := root129_rup_cert (1644378998631 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082F00AtanValue.lo = N3.frac (1644378998629) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082F00AtanValue.hi = N3.frac (1644378998631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644378998629 : Int) * 1099511627776 = (1644378998629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082F00AtanPositive.lo) = q11EdgeS003G004082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644378998631 : Int) * 1099511627776 = (1644378998631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082F00AtanPositive.hi) = q11EdgeS003G004082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082F00 : EV := ⟨⟨((553055047333 : Rat) / 1099511627776), ((553055047337 : Rat) / 1099511627776)⟩, ⟨((2334746607261 : Rat) / 2199023255552), ((2334746607263 : Rat) / 2199023255552)⟩, ⟨((1644378998629 : Rat) / 1099511627776), ((1644378998631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082F00AtU_exact : edge q11EdgeS003G004082F00U q11EdgeS003G004082Y = q11EdgeS003G004082F00 := by
  refine q11Edge082_exact q11EdgeS003G004082F00U q11EdgeS003G004082Y q11EdgeS003G004082F00LogArgument q11EdgeS003G004082F00AtanArgument q11EdgeS003G004082F00LogValue q11EdgeS003G004082F00AtanValue q11EdgeS003G004082F00
    q11EdgeS003G004082F00LogArgument_exact q11EdgeS003G004082F00AtanArgument_exact q11EdgeS003G004082F00LogValue_exact q11EdgeS003G004082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F00U = N3.frac (3637011382241961430941) (1261467645059924045000) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (1261467645059924045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261467645059924044999 rfl
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (3637011382241961430941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3637011382241961430941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082F00LogValue.lo = N3.frac (2334746607261) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G004082F00LogValue.hi = N3.frac (2334746607263) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2334746607261 : Int) * (2199023255552 : Int) = (2334746607261 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.lo) = N3.frac (2334746607261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2334746607263 : Int) * (2199023255552 : Int) = (2334746607263 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.hi) = N3.frac (2334746607263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082F00AtanValue.lo = N3.frac (1644378998629) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082F00AtanValue.hi = N3.frac (1644378998631) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2334746607261 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (135723351709 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.lo) - (1 : Rat)) = N3.frac (135723351709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3637011382241961430941 : Int) * (135723351709 : Int) * (2773996687613188983561744547840000 : Int) = (493627375001661968229618257828169 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.lo) - (1 : Rat))) = N3.frac (493627375001661968229618257828169) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1644378998629 : Int) * (4334369824395607786815225856 : Int) = (1408898002021517529759609375 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.lo) = N3.frac (1408898002021517529759609375) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((493627375001661968229618257828169 : Int) * 4334369824395607786815225856 + (1408898002021517529759609375 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (1395322096295433187275768257828169 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.lo)) = N3.frac (1395322096295433187275768257828169) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2334746607263 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (135723351711 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.hi) - (1 : Rat)) = N3.frac (135723351711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3637011382241961430941 : Int) * (135723351711 : Int) * (2773996687613188983561744547840000 : Int) = (493627375008935990994102180690051 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.hi) - (1 : Rat))) = N3.frac (493627375008935990994102180690051) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1644378998631 : Int) * (4334369824395607786815225856 : Int) = (1408898002023231122554453125 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.hi) = N3.frac (1408898002023231122554453125) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((493627375008935990994102180690051 : Int) * 4334369824395607786815225856 + (1408898002023231122554453125 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (1395322096303803909428952180690051 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.hi)) = N3.frac (1395322096303803909428952180690051) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (553055047333 : Int) * 2773996687613188983561744547840000 ≤ (1395322096295433187275768257828169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114915037817018331895868784902144 rfl
  have hInt80 : (1395322096295433187275768257828169 : Int) * 1099511627776 < ((553055047333 : Int)+1) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2659081649796170651665875762937855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.lo))) = N3.frac (553055047333) 1099511627776 := root129_rdn_cert (553055047333 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((553055047337 : Int)-1) * 2773996687613188983561744547840000 < (1395322096303803909428952180690051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996631315285330028191733384216575 rfl
  have hInt84 : (1395322096303803909428952180690051 : Int) * 1099511627776 ≤ (553055047337 : Int) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1777365372327858955370011163623424 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.hi))) = N3.frac (553055047337) 1099511627776 := root129_rup_cert (553055047337 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082F00.g.lo = N3.frac (553055047333) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (553055047333 : Int) * 1099511627776 = (553055047333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.lo))) = q11EdgeS003G004082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082F00.g.hi = N3.frac (553055047337) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (553055047337 : Int) * 1099511627776 = (553055047337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F00AtanValue.hi))) = q11EdgeS003G004082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082F00.l.lo = N3.frac (2334746607261) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2334746607261 : Int) * 2199023255552 = (2334746607261 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.lo) = q11EdgeS003G004082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082F00.l.hi = N3.frac (2334746607263) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2334746607263 : Int) * 2199023255552 = (2334746607263 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F00LogValue.hi) = q11EdgeS003G004082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082F00.a.lo = N3.frac (1644378998629) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644378998629 : Int) * 1099511627776 = (1644378998629 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082F00AtanValue.lo = q11EdgeS003G004082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082F00.a.hi = N3.frac (1644378998631) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644378998631 : Int) * 1099511627776 = (1644378998631 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082F00AtanValue.hi = q11EdgeS003G004082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082F00_exact : edge (q11EdgeS003G004082X + frequencyEdge 0) q11EdgeS003G004082Y = q11EdgeS003G004082F00 := by
  rw [q11EdgeS003G004082F00U_exact]
  exact q11EdgeS003G004082F00AtU_exact

end Li2Lean.P0.Q11Data
end
