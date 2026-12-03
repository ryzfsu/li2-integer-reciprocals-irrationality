/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082P05U : Rat := ((3828089472073962107293 : Rat) / 2500400436915760722500)
def q11EdgeS000G016082P05LogArgument : Rat := ((14659518834278357924671630831907221243787849 : Rat) / 6252002344928527116459967720873722006250000)
def q11EdgeS000G016082P05AtanArgument : Rat := ((3828089472073962107293 : Rat) / 72455697325000000000)
theorem q11EdgeS000G016082P05U_exact : q11EdgeS000G016082X - pinnedEdge 5 = q11EdgeS000G016082P05U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (28 : Int) * 5000800873831521445000) * (2500400436915760722500 : Int) = (3828089472073962107293 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 5) = N3.frac (3828089472073962107293) (2500400436915760722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P05U = N3.frac (3828089472073962107293) (2500400436915760722500) := rfl
  have hInt9 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828089472073962107293 : Int) * 2500400436915760722500 = (3828089472073962107293 : Int) * 2500400436915760722500 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 5) = q11EdgeS000G016082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P05LogArgument_exact : q11EdgeS000G016082P05U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P05LogArgument := by
  have hBridge1 : q11EdgeS000G016082P05U = N3.frac (3828089472073962107293) (2500400436915760722500) := rfl
  have hInt2 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828089472073962107293 : Int) * (3828089472073962107293 : Int) * (6252002344928527116459967720873722006250000 : Int) = (14654269006203505912516005831907221243787849 : Int) * 2500400436915760722500 * 2500400436915760722500 := rfl
  have hBridge6 : (q11EdgeS000G016082P05U * q11EdgeS000G016082P05U) = N3.frac (14654269006203505912516005831907221243787849) (6252002344928527116459967720873722006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05U ^ 2) = (q11EdgeS000G016082P05U * q11EdgeS000G016082P05U) := pow_two q11EdgeS000G016082P05U
  have hBridge8 : (q11EdgeS000G016082P05U ^ 2) = N3.frac (14654269006203505912516005831907221243787849) (6252002344928527116459967720873722006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14654269006203505912516005831907221243787849 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 6252002344928527116459967720873722006250000) * (6252002344928527116459967720873722006250000 : Int) = (14659518834278357924671630831907221243787849 : Int) * 6252002344928527116459967720873722006250000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P05U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (14659518834278357924671630831907221243787849) (6252002344928527116459967720873722006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P05LogArgument = N3.frac (14659518834278357924671630831907221243787849) (6252002344928527116459967720873722006250000) := rfl
  have hInt23 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14659518834278357924671630831907221243787849 : Int) * 6252002344928527116459967720873722006250000 = (14659518834278357924671630831907221243787849 : Int) * 6252002344928527116459967720873722006250000 := rfl
  have hBridge26 : ((q11EdgeS000G016082P05U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P05AtanArgument_exact : q11EdgeS000G016082P05U / q11EdgeS000G016082Y = q11EdgeS000G016082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P05U = N3.frac (3828089472073962107293) (2500400436915760722500) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828089472073962107293 : Int) * 1000160174766304289 * (72455697325000000000 : Int) = (3828089472073962107293 : Int) * 2500400436915760722500 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P05U / q11EdgeS000G016082Y) = N3.frac (3828089472073962107293) (72455697325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P05AtanArgument = N3.frac (3828089472073962107293) (72455697325000000000) := rfl
  have hInt10 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828089472073962107293 : Int) * 72455697325000000000 = (3828089472073962107293 : Int) * 72455697325000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P05U / q11EdgeS000G016082Y) = q11EdgeS000G016082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P05LogK : Int := 1
def q11EdgeS000G016082P05LogDown : Rat := ((1289051933015 : Rat) / 1099511627776)
def q11EdgeS000G016082P05LogUp : Rat := ((161131491627 : Rat) / 137438953472)
def q11EdgeS000G016082P05LogY : Rat := ((189540305239 : Rat) / 2388563560791)
theorem q11EdgeS000G016082P05LogK_exact : logRed q11EdgeS000G016082P05LogArgument = q11EdgeS000G016082P05LogK := by
  have hBridge1 : q11EdgeS000G016082P05LogArgument = N3.frac (14659518834278357924671630831907221243787849) (6252002344928527116459967720873722006250000) := rfl
  have hInt2 : (6252002344928527116459967720873722006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1484277415830882512239986703871045438035351 : Int) * 14659518834278357924671630831907221243787849 + (3480291838072811666765118468162790940120001 : Int) * 6252002344928527116459967720873722006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P05LogArgument.num = (14659518834278357924671630831907221243787849 : Int) ∧ q11EdgeS000G016082P05LogArgument.den = (6252002344928527116459967720873722006250000 : Nat) := N3.canonical hInt2 (-1484277415830882512239986703871045438035351) (3480291838072811666765118468162790940120001) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14659518834278357924671630831907221243787849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14659518834278357924671630831907221243787849 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14659518834278357924671630831907221243787849 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6252002344928527116459967720873722006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6252002344928527116459967720873722006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6252002344928527116459967720873722006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12504004689857054232919935441747444012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14659518834278357924671630831907221243787849 : Int) * 1 * (12504004689857054232919935441747444012500000 : Int) = (14659518834278357924671630831907221243787849 : Int) * 6252002344928527116459967720873722006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P05LogArgument / pow2z (1 : Int)) = N3.frac (14659518834278357924671630831907221243787849) (12504004689857054232919935441747444012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12504004689857054232919935441747444012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12504004689857054232919935441747444012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14659518834278357924671630831907221243787849 : Int) * 3 ≤ (4 : Int) * 12504004689857054232919935441747444012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6037462256593143157664849271268112318636453 rfl
  have hBridge42 : (q11EdgeS000G016082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12504004689857054232919935441747444012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12504004689857054232919935441747444012499999 rfl
  have hInt45 : (2 : Int) * 12504004689857054232919935441747444012500000 ≤ (14659518834278357924671630831907221243787849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18970547123120965308175021612226775706363547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14659518834278357924671630831907221243787849 : Int) - (Nat.log2 6252002344928527116459967720873722006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G016082P05LogDown_exact : rdn (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK) = q11EdgeS000G016082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogArgument = N3.frac (14659518834278357924671630831907221243787849) (6252002344928527116459967720873722006250000) := rfl
  have hInt10 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12504004689857054232919935441747444012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14659518834278357924671630831907221243787849 : Int) * 1 * (12504004689857054232919935441747444012500000 : Int) = (14659518834278357924671630831907221243787849 : Int) * 6252002344928527116459967720873722006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK) = N3.frac (14659518834278357924671630831907221243787849) (12504004689857054232919935441747444012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12504004689857054232919935441747444012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289051933015 : Int) * 12504004689857054232919935441747444012500000 ≤ (14659518834278357924671630831907221243787849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1465985064923177365307234617532359312193824 rfl
  have hInt18 : (14659518834278357924671630831907221243787849 : Int) * 1099511627776 < ((1289051933015 : Int)+1) * 12504004689857054232919935441747444012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11038019624933876867612700824215084700306175 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK)) = N3.frac (1289051933015) 1099511627776 := root129_rdn_cert (1289051933015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P05LogDown = N3.frac (1289051933015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289051933015 : Int) * 1099511627776 = (1289051933015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK)) = q11EdgeS000G016082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P05LogUp_exact : rup (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK) = q11EdgeS000G016082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogArgument = N3.frac (14659518834278357924671630831907221243787849) (6252002344928527116459967720873722006250000) := rfl
  have hInt10 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12504004689857054232919935441747444012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14659518834278357924671630831907221243787849 : Int) * 1 * (12504004689857054232919935441747444012500000 : Int) = (14659518834278357924671630831907221243787849 : Int) * 6252002344928527116459967720873722006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK) = N3.frac (14659518834278357924671630831907221243787849) (12504004689857054232919935441747444012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12504004689857054232919935441747444012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289051933016 : Int)-1) * 12504004689857054232919935441747444012500000 < (14659518834278357924671630831907221243787849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465985064923177365307234617532359312193823 rfl
  have hInt18 : (14659518834278357924671630831907221243787849 : Int) * 1099511627776 ≤ (1289051933016 : Int) * 12504004689857054232919935441747444012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11038019624933876867612700824215084700306176 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK)) = N3.frac (1289051933016) 1099511627776 := root129_rup_cert (1289051933016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P05LogUp = N3.frac (161131491627) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289051933016 : Int) * 137438953472 = (161131491627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P05LogArgument / pow2z q11EdgeS000G016082P05LogK)) = q11EdgeS000G016082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P05LogY_exact : logCoordinate q11EdgeS000G016082P05LogDown = q11EdgeS000G016082P05LogY := by
  have hBridge1 : q11EdgeS000G016082P05LogDown = N3.frac (1289051933015) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289051933015 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189540305239 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P05LogDown - (1 : Rat)) = N3.frac (189540305239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289051933015 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388563560791 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P05LogDown + (1 : Rat)) = N3.frac (2388563560791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189540305239 : Int) * 1099511627776 * (2388563560791 : Int) = (189540305239 : Int) * 1099511627776 * (2388563560791 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P05LogDown - (1 : Rat)) / (q11EdgeS000G016082P05LogDown + (1 : Rat))) = N3.frac (189540305239) (2388563560791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P05LogDown = ((q11EdgeS000G016082P05LogDown - (1 : Rat)) / (q11EdgeS000G016082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P05LogDown = N3.frac (189540305239) (2388563560791) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt23 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189540305239 : Int) * 2388563560791 = (189540305239 : Int) * 2388563560791 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P05LogDown = q11EdgeS000G016082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P05LogH0 : Rat := ((2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372 : Rat) / 2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385)
def q11EdgeS000G016082P05LogH1 : Rat := ((136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347 : Rat) / 407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585)
def q11EdgeS000G016082P05LogH2 : Rat := ((14363825140391383156391843586178306674742699986987784570774322976895590319712 : Rat) / 71495967057380679847532129857899709918197198107498634204761345637307581652785)
def q11EdgeS000G016082P05LogH3 : Rat := ((359809493441110202166110498089336081150137130239511 : Rat) / 2506328169836294144194943832485560117878022965039597)
def q11EdgeS000G016082P05LogH4 : Rat := ((7008991607679470255069620 : Rat) / 62757594723324392678002491)
def q11EdgeS000G016082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P05LogP1 : Rat := ((35925527310093290847121 : Rat) / 5705235883938581152545681)
def q11EdgeS000G016082P05LogP2 : Rat := ((1290643512508258881852045743931176553793988641 : Rat) / 32549716491380443431103166655656624907506791753761)
def q11EdgeS000G016082P05LogP3 : Rat := ((46367048756210186287138851183565499644595805141500940336836341552561 : Rat) / 185703810538651116487096441189349895891421293785710738194185313343656056241)
def q11EdgeS000G016082P05LogP4 : Rat := ((1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881 : Rat) / 1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121)
def q11EdgeS000G016082P05LogP5 : Rat := ((59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601 : Rat) / 6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401)
def q11EdgeS000G016082P05LogP6 : Rat := ((2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721 : Rat) / 34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081)
theorem q11EdgeS000G016082P05LogH6_exact : hsum (q11EdgeS000G016082P05LogY ^ 2) 6 0 = q11EdgeS000G016082P05LogH6 := by
  have hBridge1 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt2 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge6 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge8 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P05LogH5_exact : hsum (q11EdgeS000G016082P05LogY ^ 2) 5 1 = q11EdgeS000G016082P05LogH5 := by
  have hBridge1 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt2 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge6 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge8 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35925527310093290847121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5705235883938581152545681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH6)) = q11EdgeS000G016082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 5 0 q11EdgeS000G016082P05LogH6 q11EdgeS000G016082P05LogH5 q11EdgeS000G016082P05LogH6_exact hBridge32
theorem q11EdgeS000G016082P05LogH4_exact : hsum (q11EdgeS000G016082P05LogY ^ 2) 4 2 = q11EdgeS000G016082P05LogH4 := by
  have hBridge1 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt2 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge6 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge8 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogH4 = N3.frac (7008991607679470255069620) (62757594723324392678002491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62757594723324392678002491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35925527310093290847121 : Int) * (1 : Int) * (62757594723324392678002491 : Int) = (35925527310093290847121 : Int) * 5705235883938581152545681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH5) = N3.frac (35925527310093290847121) (62757594723324392678002491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62757594723324392678002491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62757594723324392678002491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62757594723324392678002491 + (35925527310093290847121 : Int) * 9) * (62757594723324392678002491 : Int) = (7008991607679470255069620 : Int) * 9 * 62757594723324392678002491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH5)) = N3.frac (7008991607679470255069620) (62757594723324392678002491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62757594723324392678002491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62757594723324392678002491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7008991607679470255069620 : Int) * 62757594723324392678002491 = (7008991607679470255069620 : Int) * 62757594723324392678002491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH5)) = q11EdgeS000G016082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 4 1 q11EdgeS000G016082P05LogH5 q11EdgeS000G016082P05LogH4 q11EdgeS000G016082P05LogH5_exact hBridge32
theorem q11EdgeS000G016082P05LogH3_exact : hsum (q11EdgeS000G016082P05LogY ^ 2) 3 3 = q11EdgeS000G016082P05LogH3 := by
  have hBridge1 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt2 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge6 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge8 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogH3 = N3.frac (359809493441110202166110498089336081150137130239511) (2506328169836294144194943832485560117878022965039597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P05LogH4 = N3.frac (7008991607679470255069620) (62757594723324392678002491) := rfl
  have hInt19 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62757594723324392678002491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358046881405184877742134833212222873982574709291371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35925527310093290847121 : Int) * (7008991607679470255069620 : Int) * (358046881405184877742134833212222873982574709291371 : Int) = (251801719417903489139380696730458166794631564020 : Int) * 5705235883938581152545681 * 62757594723324392678002491 := rfl
  have hBridge23 : ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH4) = N3.frac (251801719417903489139380696730458166794631564020) (358046881405184877742134833212222873982574709291371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358046881405184877742134833212222873982574709291371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2506328169836294144194943832485560117878022965039597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 358046881405184877742134833212222873982574709291371 + (251801719417903489139380696730458166794631564020 : Int) * 7) * (2506328169836294144194943832485560117878022965039597 : Int) = (359809493441110202166110498089336081150137130239511 : Int) * 7 * 358046881405184877742134833212222873982574709291371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH4)) = N3.frac (359809493441110202166110498089336081150137130239511) (2506328169836294144194943832485560117878022965039597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2506328169836294144194943832485560117878022965039597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2506328169836294144194943832485560117878022965039597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359809493441110202166110498089336081150137130239511 : Int) * 2506328169836294144194943832485560117878022965039597 = (359809493441110202166110498089336081150137130239511 : Int) * 2506328169836294144194943832485560117878022965039597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH4)) = q11EdgeS000G016082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 3 2 q11EdgeS000G016082P05LogH4 q11EdgeS000G016082P05LogH3 q11EdgeS000G016082P05LogH4_exact hBridge32
theorem q11EdgeS000G016082P05LogH2_exact : hsum (q11EdgeS000G016082P05LogY ^ 2) 2 4 = q11EdgeS000G016082P05LogH2 := by
  have hBridge1 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt2 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge6 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge8 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogH2 = N3.frac (14363825140391383156391843586178306674742699986987784570774322976895590319712) (71495967057380679847532129857899709918197198107498634204761345637307581652785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P05LogH3 = N3.frac (359809493441110202166110498089336081150137130239511) (2506328169836294144194943832485560117878022965039597) := rfl
  have hInt19 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2506328169836294144194943832485560117878022965039597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14299193411476135969506425971579941983639439621499726840952269127461516330557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35925527310093290847121 : Int) * (359809493441110202166110498089336081150137130239511 : Int) * (14299193411476135969506425971579941983639439621499726840952269127461516330557 : Int) = (12926345783049437377083522919672938220652073097611545964410769886814797831 : Int) * 5705235883938581152545681 * 2506328169836294144194943832485560117878022965039597 := rfl
  have hBridge23 : ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH3) = N3.frac (12926345783049437377083522919672938220652073097611545964410769886814797831) (14299193411476135969506425971579941983639439621499726840952269127461516330557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14299193411476135969506425971579941983639439621499726840952269127461516330557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71495967057380679847532129857899709918197198107498634204761345637307581652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14299193411476135969506425971579941983639439621499726840952269127461516330557 + (12926345783049437377083522919672938220652073097611545964410769886814797831 : Int) * 5) * (71495967057380679847532129857899709918197198107498634204761345637307581652785 : Int) = (14363825140391383156391843586178306674742699986987784570774322976895590319712 : Int) * 5 * 14299193411476135969506425971579941983639439621499726840952269127461516330557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH3)) = N3.frac (14363825140391383156391843586178306674742699986987784570774322976895590319712) (71495967057380679847532129857899709918197198107498634204761345637307581652785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71495967057380679847532129857899709918197198107498634204761345637307581652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71495967057380679847532129857899709918197198107498634204761345637307581652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14363825140391383156391843586178306674742699986987784570774322976895590319712 : Int) * 71495967057380679847532129857899709918197198107498634204761345637307581652785 = (14363825140391383156391843586178306674742699986987784570774322976895590319712 : Int) * 71495967057380679847532129857899709918197198107498634204761345637307581652785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH3)) = q11EdgeS000G016082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 2 3 q11EdgeS000G016082P05LogH3 q11EdgeS000G016082P05LogH2 q11EdgeS000G016082P05LogH3_exact hBridge32
theorem q11EdgeS000G016082P05LogH1_exact : hsum (q11EdgeS000G016082P05LogY ^ 2) 1 5 = q11EdgeS000G016082P05LogH1 := by
  have hBridge1 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt2 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge6 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge8 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogH1 = N3.frac (136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347) (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P05LogH2 = N3.frac (14363825140391383156391843586178306674742699986987784570774322976895590319712) (71495967057380679847532129857899709918197198107498634204761345637307581652785) := rfl
  have hInt19 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71495967057380679847532129857899709918197198107498634204761345637307581652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35925527310093290847121 : Int) * (14363825140391383156391843586178306674742699986987784570774322976895590319712 : Int) * (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) = (516027992358535233088874206704645780886993660402306374330246414052909619018814931466415299704749152 : Int) * 5705235883938581152545681 * 71495967057380679847532129857899709918197198107498634204761345637307581652785 := rfl
  have hBridge23 : ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH2) = N3.frac (516027992358535233088874206704645780886993660402306374330246414052909619018814931466415299704749152) (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 + (516027992358535233088874206704645780886993660402306374330246414052909619018814931466415299704749152 : Int) * 3) * (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) = (136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347 : Int) * 3 * 407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH2)) = N3.frac (136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347) (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347 : Int) * 407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 = (136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347 : Int) * 407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH2)) = q11EdgeS000G016082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 1 4 q11EdgeS000G016082P05LogH2 q11EdgeS000G016082P05LogH1 q11EdgeS000G016082P05LogH2_exact hBridge32
theorem q11EdgeS000G016082P05LogH0_exact : hsum (q11EdgeS000G016082P05LogY ^ 2) 0 6 = q11EdgeS000G016082P05LogH0 := by
  have hBridge1 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt2 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge6 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge8 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P05LogH0 = N3.frac (2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372) (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P05LogH1 = N3.frac (136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347) (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585) := rfl
  have hInt19 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35925527310093290847121 : Int) * (136483146929911515839808766091499163647390972160881247310755463671440305698433524564423631223769206347 : Int) * (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) = (4903229022398011446581378767123824131979821277786717075863785806319545049744210017891547085008210186852150171740705479876987 : Int) * 5705235883938581152545681 * 407901356812658941820159675654383553599511935501436822809275651772162188238244128898871647772193371585 := rfl
  have hBridge23 : ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH1) = N3.frac (4903229022398011446581378767123824131979821277786717075863785806319545049744210017891547085008210186852150171740705479876987) (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 + (4903229022398011446581378767123824131979821277786717075863785806319545049744210017891547085008210186852150171740705479876987 : Int) * 1) * (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) = (2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372 : Int) * 1 * 2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH1)) = N3.frac (2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372) (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372 : Int) * 2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 = (2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372 : Int) * 2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P05LogY ^ 2) * q11EdgeS000G016082P05LogH1)) = q11EdgeS000G016082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 0 5 q11EdgeS000G016082P05LogH1 q11EdgeS000G016082P05LogH0 q11EdgeS000G016082P05LogH1_exact hBridge32
theorem q11EdgeS000G016082P05LogP0_exact : (q11EdgeS000G016082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P05LogP0 := by
  have hBridge1 : q11EdgeS000G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P05LogP1_exact : (q11EdgeS000G016082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P05LogP1 := by
  have hBridge1 : q11EdgeS000G016082P05LogP1 = N3.frac (35925527310093290847121) (5705235883938581152545681) := rfl
  have hBridge2 : q11EdgeS000G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt4 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge8 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge10 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35925527310093290847121 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 1 * 5705235883938581152545681 := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogP0 * (q11EdgeS000G016082P05LogY ^ 2)) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35925527310093290847121 : Int) * 5705235883938581152545681 = (35925527310093290847121 : Int) * 5705235883938581152545681 := rfl
  have hBridge19 : (q11EdgeS000G016082P05LogP0 * (q11EdgeS000G016082P05LogY ^ 2)) = q11EdgeS000G016082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 0 q11EdgeS000G016082P05LogP0 q11EdgeS000G016082P05LogP1 q11EdgeS000G016082P05LogP0_exact hBridge19
theorem q11EdgeS000G016082P05LogP2_exact : (q11EdgeS000G016082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P05LogP2 := by
  have hBridge1 : q11EdgeS000G016082P05LogP2 = N3.frac (1290643512508258881852045743931176553793988641) (32549716491380443431103166655656624907506791753761) := rfl
  have hBridge2 : q11EdgeS000G016082P05LogP1 = N3.frac (35925527310093290847121) (5705235883938581152545681) := rfl
  have hBridge3 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt4 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge8 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge10 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge9.trans hBridge8
  have hInt11 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32549716491380443431103166655656624907506791753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35925527310093290847121 : Int) * (35925527310093290847121 : Int) * (32549716491380443431103166655656624907506791753761 : Int) = (1290643512508258881852045743931176553793988641 : Int) * 5705235883938581152545681 * 5705235883938581152545681 := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogP1 * (q11EdgeS000G016082P05LogY ^ 2)) = N3.frac (1290643512508258881852045743931176553793988641) (32549716491380443431103166655656624907506791753761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32549716491380443431103166655656624907506791753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32549716491380443431103166655656624907506791753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1290643512508258881852045743931176553793988641 : Int) * 32549716491380443431103166655656624907506791753761 = (1290643512508258881852045743931176553793988641 : Int) * 32549716491380443431103166655656624907506791753761 := rfl
  have hBridge19 : (q11EdgeS000G016082P05LogP1 * (q11EdgeS000G016082P05LogY ^ 2)) = q11EdgeS000G016082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 1 q11EdgeS000G016082P05LogP1 q11EdgeS000G016082P05LogP2 q11EdgeS000G016082P05LogP1_exact hBridge19
theorem q11EdgeS000G016082P05LogP3_exact : (q11EdgeS000G016082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P05LogP3 := by
  have hBridge1 : q11EdgeS000G016082P05LogP3 = N3.frac (46367048756210186287138851183565499644595805141500940336836341552561) (185703810538651116487096441189349895891421293785710738194185313343656056241) := rfl
  have hBridge2 : q11EdgeS000G016082P05LogP2 = N3.frac (1290643512508258881852045743931176553793988641) (32549716491380443431103166655656624907506791753761) := rfl
  have hBridge3 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt4 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge8 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge10 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge9.trans hBridge8
  have hInt11 : (32549716491380443431103166655656624907506791753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185703810538651116487096441189349895891421293785710738194185313343656056241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1290643512508258881852045743931176553793988641 : Int) * (35925527310093290847121 : Int) * (185703810538651116487096441189349895891421293785710738194185313343656056241 : Int) = (46367048756210186287138851183565499644595805141500940336836341552561 : Int) * 32549716491380443431103166655656624907506791753761 * 5705235883938581152545681 := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogP2 * (q11EdgeS000G016082P05LogY ^ 2)) = N3.frac (46367048756210186287138851183565499644595805141500940336836341552561) (185703810538651116487096441189349895891421293785710738194185313343656056241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185703810538651116487096441189349895891421293785710738194185313343656056241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185703810538651116487096441189349895891421293785710738194185313343656056241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46367048756210186287138851183565499644595805141500940336836341552561 : Int) * 185703810538651116487096441189349895891421293785710738194185313343656056241 = (46367048756210186287138851183565499644595805141500940336836341552561 : Int) * 185703810538651116487096441189349895891421293785710738194185313343656056241 := rfl
  have hBridge19 : (q11EdgeS000G016082P05LogP2 * (q11EdgeS000G016082P05LogY ^ 2)) = q11EdgeS000G016082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 2 q11EdgeS000G016082P05LogP2 q11EdgeS000G016082P05LogP3 q11EdgeS000G016082P05LogP2_exact hBridge19
theorem q11EdgeS000G016082P05LogP4_exact : (q11EdgeS000G016082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P05LogP4 := by
  have hBridge1 : q11EdgeS000G016082P05LogP4 = N3.frac (1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881) (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121) := rfl
  have hBridge2 : q11EdgeS000G016082P05LogP3 = N3.frac (46367048756210186287138851183565499644595805141500940336836341552561) (185703810538651116487096441189349895891421293785710738194185313343656056241) := rfl
  have hBridge3 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt4 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge8 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge10 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge9.trans hBridge8
  have hInt11 : (185703810538651116487096441189349895891421293785710738194185313343656056241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46367048756210186287138851183565499644595805141500940336836341552561 : Int) * (35925527310093290847121 : Int) * (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 : Int) = (1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881 : Int) * 185703810538651116487096441189349895891421293785710738194185313343656056241 * 5705235883938581152545681 := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogP3 * (q11EdgeS000G016082P05LogY ^ 2)) = N3.frac (1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881) (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881 : Int) * 1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 = (1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881 : Int) * 1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 := rfl
  have hBridge19 : (q11EdgeS000G016082P05LogP3 * (q11EdgeS000G016082P05LogY ^ 2)) = q11EdgeS000G016082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 3 q11EdgeS000G016082P05LogP3 q11EdgeS000G016082P05LogP4 q11EdgeS000G016082P05LogP3_exact hBridge19
theorem q11EdgeS000G016082P05LogP5_exact : (q11EdgeS000G016082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P05LogP5 := by
  have hBridge1 : q11EdgeS000G016082P05LogP5 = N3.frac (59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601) (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401) := rfl
  have hBridge2 : q11EdgeS000G016082P05LogP4 = N3.frac (1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881) (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121) := rfl
  have hBridge3 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt4 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge8 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge10 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge9.trans hBridge8
  have hInt11 : (1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1665760676379656200815761857645464581829987470457464413552988257444459547325486908037026881 : Int) * (35925527310093290847121 : Int) * (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 : Int) = (59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601 : Int) * 1059484043669244004727687469232165074284446585718017721582534160447174514904530204932134150057645121 * 5705235883938581152545681 := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogP4 * (q11EdgeS000G016082P05LogY ^ 2)) = N3.frac (59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601) (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601 : Int) * 6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 = (59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601 : Int) * 6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 := rfl
  have hBridge19 : (q11EdgeS000G016082P05LogP4 * (q11EdgeS000G016082P05LogY ^ 2)) = q11EdgeS000G016082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 4 q11EdgeS000G016082P05LogP4 q11EdgeS000G016082P05LogP5 q11EdgeS000G016082P05LogP4_exact hBridge19
theorem q11EdgeS000G016082P05LogP6_exact : (q11EdgeS000G016082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P05LogP6 := by
  have hBridge1 : q11EdgeS000G016082P05LogP6 = N3.frac (2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721) (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081) := rfl
  have hBridge2 : q11EdgeS000G016082P05LogP5 = N3.frac (59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601) (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401) := rfl
  have hBridge3 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hInt4 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge8 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge10 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge9.trans hBridge8
  have hInt11 : (6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59843330671356810995417804957683313047119690648199977537970806591468312023589976639509678568134189370962738459601 : Int) * (35925527310093290847121 : Int) * (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 : Int) = (2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721 : Int) * 6044606384402121634065861850432689728498684486409408546808872355877043172119184758987265098910200961946294162212965239272401 * 5705235883938581152545681 := rfl
  have hBridge15 : (q11EdgeS000G016082P05LogP5 * (q11EdgeS000G016082P05LogY ^ 2)) = N3.frac (2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721) (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721 : Int) * 34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 = (2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721 : Int) * 34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 := rfl
  have hBridge19 : (q11EdgeS000G016082P05LogP5 * (q11EdgeS000G016082P05LogY ^ 2)) = q11EdgeS000G016082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05LogY ^ 2) 5 q11EdgeS000G016082P05LogP5 q11EdgeS000G016082P05LogP6 q11EdgeS000G016082P05LogP5_exact hBridge19
def q11EdgeS000G016082P05LogPositive : QI := ⟨((468495355145 : Rat) / 549755813888), ((234247677573 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082P05LogPositive_exact : logPos q11EdgeS000G016082P05LogArgument q11EdgeS000G016082P05LogK = q11EdgeS000G016082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P05LogArgument q11EdgeS000G016082P05LogK q11EdgeS000G016082P05LogDown q11EdgeS000G016082P05LogUp q11EdgeS000G016082P05LogY q11EdgeS000G016082P05LogH0 q11EdgeS000G016082P05LogP6 q11EdgeS000G016082P05LogPositive
    q11EdgeS000G016082P05LogDown_exact q11EdgeS000G016082P05LogUp_exact q11EdgeS000G016082P05LogY_exact q11EdgeS000G016082P05LogH0_exact q11EdgeS000G016082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P05LogDown = N3.frac (1289051933015) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P05LogUp = N3.frac (161131491627) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G016082P05LogY = N3.frac (189540305239) (2388563560791) := rfl
  have hBridge7 : q11EdgeS000G016082P05LogH0 = N3.frac (2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372) (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385) := rfl
  have hBridge8 : q11EdgeS000G016082P05LogP6 = N3.frac (2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721) (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289051933015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289051933014 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388563560791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388563560790 rfl
  have hInt15 : (0 : Int) * 2388563560791 ≤ (189540305239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189540305239 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G016082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189540305239 : Int) * (2332076687017214840561938191183709369603973348545409007597279642818981166315630342227988610165435580536175402623732322599751372 : Int) * (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 : Int) = (442022527097998769327750483042411812639001377030517759952088453485950584686456800082582992499772038222217853094945945890987293074389037908 : Int) * 2388563560791 * 2327173457994816829115356812416585545471993527267622290521415857012661621265886132210097063080427370349323252451991617119874385 := rfl
  have hBridge21 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0) = N3.frac (442022527097998769327750483042411812639001377030517759952088453485950584686456800082582992499772038222217853094945945890987293074389037908) (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (442022527097998769327750483042411812639001377030517759952088453485950584686456800082582992499772038222217853094945945890987293074389037908 : Int) * (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 : Int) = (884045054195997538655500966084823625278002754061035519904176906971901169372913600165165984999544076444435706189891891781974586148778075816 : Int) * 1 * 5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) = N3.frac (884045054195997538655500966084823625278002754061035519904176906971901169372913600165165984999544076444435706189891891781974586148778075816) (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82371776637637886094151052365659470688013275290633133502824230922269877065212384097384792405811272452082350988810038122122334779599172654784759645185279492974071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189540305239 : Int) * (2149903210360772583183263635415720871479406393052471523111406811682853325093368799404875641065090974742933238365602805193532143925658721 : Int) * (82371776637637886094151052365659470688013275290633133502824230922269877065212384097384792405811272452082350988810038122122334779599172654784759645185279492974071 : Int) = (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319 : Int) * 2388563560791 * 34485905248575229474960275225401953710086881634397206549536425374247342446345759466549551089932301211170575142984310278945118525107861857117355050081 := rfl
  have hBridge31 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) = N3.frac (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319) (82371776637637886094151052365659470688013275290633133502824230922269877065212384097384792405811272452082350988810038122122334779599172654784759645185279492974071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388563560791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189540305239 : Int) * (189540305239 : Int) * (5705235883938581152545681 : Int) = (35925527310093290847121 : Int) * 2388563560791 * 2388563560791 := rfl
  have hBridge36 : (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) = N3.frac (35925527310093290847121) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G016082P05LogY ^ 2) = (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogY) := pow_two q11EdgeS000G016082P05LogY
  have hBridge38 : (q11EdgeS000G016082P05LogY ^ 2) = N3.frac (35925527310093290847121) (5705235883938581152545681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5705235883938581152545681 - (35925527310093290847121 : Int) * 1) * (5705235883938581152545681 : Int) = (5669310356628487861698560 : Int) * 1 * 5705235883938581152545681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2)) = N3.frac (5669310356628487861698560) (5705235883938581152545681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82371776637637886094151052365659470688013275290633133502824230922269877065212384097384792405811272452082350988810038122122334779599172654784759645185279492974071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5705235883938581152545681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81853086513096802047848939738861153787425871839772491308449258579359772964368513657661045641576277602128567175207532173094421048934285366290278018718507162664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5669310356628487861698560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319 : Int) * 5705235883938581152545681 * (81853086513096802047848939738861153787425871839772491308449258579359772964368513657661045641576277602128567175207532173094421048934285366290278018718507162664960 : Int) = (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319 : Int) * 82371776637637886094151052365659470688013275290633133502824230922269877065212384097384792405811272452082350988810038122122334779599172654784759645185279492974071 * (5669310356628487861698560 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))) = N3.frac (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319) (81853086513096802047848939738861153787425871839772491308449258579359772964368513657661045641576277602128567175207532173094421048934285366290278018718507162664960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81853086513096802047848939738861153787425871839772491308449258579359772964368513657661045641576277602128567175207532173094421048934285366290278018718507162664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319 : Int) * (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 : Int) = (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319 : Int) * 1 * 81853086513096802047848939738861153787425871839772491308449258579359772964368513657661045641576277602128567175207532173094421048934285366290278018718507162664960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2)))) = N3.frac (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319) (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G016082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G016082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G016082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G016082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((161131491627 : Int) * 1099511627776 - (1289051933015 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G016082P05LogUp - q11EdgeS000G016082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289051933015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289051933015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289051933015 : Int) = (1 : Int) * 1099511627776 * (1289051933015 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G016082P05LogUp - q11EdgeS000G016082P05LogDown) / q11EdgeS000G016082P05LogDown) = N3.frac (1) (1289051933015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13642181085516133674641489956476858964570978639962081884741543096559962160728085609610174273596046267021427862534588695515736841489047561048379669786417860444160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((884045054195997538655500966084823625278002754061035519904176906971901169372913600165165984999544076444435706189891891781974586148778075816 : Int) * 40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 - (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319 : Int) * 5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535) * (13642181085516133674641489956476858964570978639962081884741543096559962160728085609610174273596046267021427862534588695515736841489047561048379669786417860444160 : Int) = (2169664840467206889851823782423554601639117383453172831633874044854121145564341336446928908796490930614229272561406638822525872535707711259788806452568472215043 : Int) * 5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 * 40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) = N3.frac (2169664840467206889851823782423554601639117383453172831633874044854121145564341336446928908796490930614229272561406638822525872535707711259788806452568472215043) (13642181085516133674641489956476858964570978639962081884741543096559962160728085609610174273596046267021427862534588695515736841489047561048379669786417860444160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G016082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13642181085516133674641489956476858964570978639962081884741543096559962160728085609610174273596046267021427862534588695515736841489047561048379669786417860444160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1301019772101987235511921878478704353768442024227340877985147771507259574959572373353021075591663958265440737012347096969197925709633594612920729616777216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2169664840467206889851823782423554601639117383453172831633874044854121145564341336446928908796490930614229272561406638822525872535707711259788806452568472215043 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13642181085516133674641489956476858964570978639962081884741543096559962160728085609610174273596046267021427862534588695515736841489047561048379669786417860444160) * (1301019772101987235511921878478704353768442024227340877985147771507259574959572373353021075591663958265440737012347096969197925709633594612920729616777216000000000000000000000 : Int) = (1108713550241558942793339392122886126367048625345238883226740403478834199758246321099233807422959610188454659967979972175141593819745797651928142330381332930430802024770764947 : Int) * 13642181085516133674641489956476858964570978639962081884741543096559962160728085609610174273596046267021427862534588695515736841489047561048379669786417860444160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) + ((q11EdgeS000G016082P05LogK : Rat) * L2.lo)) = N3.frac (1108713550241558942793339392122886126367048625345238883226740403478834199758246321099233807422959610188454659967979972175141593819745797651928142330381332930430802024770764947) (1301019772101987235511921878478704353768442024227340877985147771507259574959572373353021075591663958265440737012347096969197925709633594612920729616777216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5846649036649771574846352838490082413387562274269463664889232755668555211740608118404360402969734114437754798229109440935315789209591811877877001337036225904640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((884045054195997538655500966084823625278002754061035519904176906971901169372913600165165984999544076444435706189891891781974586148778075816 : Int) * 40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 + (407493310726086862728418307732904544639429777241693461433891290089071810500663220413999090552313146420079605558015101174616737028227433702482339319 : Int) * 5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535) * (5846649036649771574846352838490082413387562274269463664889232755668555211740608118404360402969734114437754798229109440935315789209591811877877001337036225904640 : Int) = (929856360200347950882417645856588663076116851349828193493729360212175888467600307565969721832900112860541777711008582239813378258496052464774696317872911617681 : Int) * 5558601721406404352173588430366259012158645906255655851051876547469053950063232028927696039515116942939636041413822518767529476930231238535 * 40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) = N3.frac (929856360200347950882417645856588663076116851349828193493729360212175888467600307565969721832900112860541777711008582239813378258496052464774696317872911617681) (5846649036649771574846352838490082413387562274269463664889232755668555211740608118404360402969734114437754798229109440935315789209591811877877001337036225904640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5846649036649771574846352838490082413387562274269463664889232755668555211740608118404360402969734114437754798229109440935315789209591811877877001337036225904640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289051933015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((929856360200347950882417645856588663076116851349828193493729360212175888467600307565969721832900112860541777711008582239813378258496052464774696317872911617681 : Int) * 1289051933015 + (1 : Int) * 5846649036649771574846352838490082413387562274269463664889232755668555211740608118404360402969734114437754798229109440935315789209591811877877001337036225904640) * (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 : Int) = (6508994521434184992420362644701521332331711914120621679318127105204693595296719547463714218369281933879463169419608419234038629347324058913233889231165978142199 : Int) * 5846649036649771574846352838490082413387562274269463664889232755668555211740608118404360402969734114437754798229109440935315789209591811877877001337036225904640 * 1289051933015 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) + ((q11EdgeS000G016082P05LogUp - q11EdgeS000G016082P05LogDown) / q11EdgeS000G016082P05LogDown)) = N3.frac (6508994521434184992420362644701521332331711914120621679318127105204693595296719547463714218369281933879463169419608419234038629347324058913233889231165978142199) (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G016082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3903059316305961706535765635436113061305326072682022633955443314521778724878717120059063226774991874796322211037041290907593777128900783838762188850331648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6508994521434184992420362644701521332331711914120621679318127105204693595296719547463714218369281933879463169419608419234038629347324058913233889231165978142199 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480) * (3903059316305961706535765635436113061305326072682022633955443314521778724878717120059063226774991874796322211037041290907593777128900783838762188850331648000000000000000000000 : Int) = (3326140650727782404218661998150523110740844308350640294824704577074897565806294155044661812213145473981349647567149511401478142906362321546598510128458576292609920399393095239 : Int) * 40926543256548401023924469869430576893712935919886245654224629289679886482184256828830522820788138801064283587603766086547210524467142683145139009359253581332480 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) + ((q11EdgeS000G016082P05LogUp - q11EdgeS000G016082P05LogDown) / q11EdgeS000G016082P05LogDown)) + ((q11EdgeS000G016082P05LogK : Rat) * L2.hi)) = N3.frac (3326140650727782404218661998150523110740844308350640294824704577074897565806294155044661812213145473981349647567149511401478142906362321546598510128458576292609920399393095239) (3903059316305961706535765635436113061305326072682022633955443314521778724878717120059063226774991874796322211037041290907593777128900783838762188850331648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1301019772101987235511921878478704353768442024227340877985147771507259574959572373353021075591663958265440737012347096969197925709633594612920729616777216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936990710290 : Int) * 1301019772101987235511921878478704353768442024227340877985147771507259574959572373353021075591663958265440737012347096969197925709633594612920729616777216000000000000000000000 ≤ (1108713550241558942793339392122886126367048625345238883226740403478834199758246321099233807422959610188454659967979972175141593819745797651928142330381332930430802024770764947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229485071725066725104619948512936834825256766945889824402231106234542048273850690055438455681984770266044355668850521767489394800518383572266228613810659184900440132652367872 rfl
  have hInt114 : (1108713550241558942793339392122886126367048625345238883226740403478834199758246321099233807422959610188454659967979972175141593819745797651928142330381332930430802024770764947 : Int) * 1099511627776 < ((936990710290 : Int)+1) * 1301019772101987235511921878478704353768442024227340877985147771507259574959572373353021075591663958265440737012347096969197925709633594612920729616777216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071534700376920510407301929965767518943185257281451053582916665272717526685721683297582619909679187999396381343496575201708530909115211040654501002966556815099559867347632127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) + ((q11EdgeS000G016082P05LogK : Rat) * L2.lo))) = N3.frac (936990710290) 1099511627776 := root129_rdn_cert (936990710290 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3903059316305961706535765635436113061305326072682022633955443314521778724878717120059063226774991874796322211037041290907593777128900783838762188850331648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936990710292 : Int)-1) * 3903059316305961706535765635436113061305326072682022633955443314521778724878717120059063226774991874796322211037041290907593777128900783838762188850331648000000000000000000000 < (3326140650727782404218661998150523110740844308350640294824704577074897565806294155044661812213145473981349647567149511401478142906362321546598510128458576292609920399393095239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200012644398323280441830091912930299507501158117951998389512835297137166427054397923571161161116987863558666800450681759687597386408758171780530838427289742490188727885758463 rfl
  have hInt118 : (3326140650727782404218661998150523110740844308350640294824704577074897565806294155044661812213145473981349647567149511401478142906362321546598510128458576292609920399393095239 : Int) * 1099511627776 ≤ (936990710292 : Int) * 3903059316305961706535765635436113061305326072682022633955443314521778724878717120059063226774991874796322211037041290907593777128900783838762188850331648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3703046671907638426093935543523182761797824914564070635565930479224641558451662722135492065613874886932763544236590609147906179742492025666981658011904358257509811272114241536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) + ((q11EdgeS000G016082P05LogUp - q11EdgeS000G016082P05LogDown) / q11EdgeS000G016082P05LogDown)) + ((q11EdgeS000G016082P05LogK : Rat) * L2.hi))) = N3.frac (936990710292) 1099511627776 := root129_rup_cert (936990710292 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G016082P05LogPositive.lo = N3.frac (468495355145) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G016082P05LogPositive.hi = N3.frac (234247677573) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936990710290 : Int) * 549755813888 = (468495355145 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) + ((q11EdgeS000G016082P05LogK : Rat) * L2.lo))) = q11EdgeS000G016082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936990710292 : Int) * 274877906944 = (234247677573 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P05LogY * q11EdgeS000G016082P05LogP6) / ((1 : Rat) - (q11EdgeS000G016082P05LogY ^ 2))))) + ((q11EdgeS000G016082P05LogUp - q11EdgeS000G016082P05LogDown) / q11EdgeS000G016082P05LogDown)) + ((q11EdgeS000G016082P05LogK : Rat) * L2.hi))) = q11EdgeS000G016082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G016082P05LogValue : QI := ⟨((468495355145 : Rat) / 549755813888), ((234247677573 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082P05LogValue_exact : logI q11EdgeS000G016082P05LogArgument = q11EdgeS000G016082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P05LogArgument q11EdgeS000G016082P05LogK q11EdgeS000G016082P05LogPositive q11EdgeS000G016082P05LogValue q11EdgeS000G016082P05LogK_exact q11EdgeS000G016082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P05LogArgument = N3.frac (14659518834278357924671630831907221243787849) (6252002344928527116459967720873722006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6252002344928527116459967720873722006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252002344928527116459967720873722006249999 rfl
  have hInt7 : (0 : Int) * 6252002344928527116459967720873722006250000 < (14659518834278357924671630831907221243787849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14659518834278357924671630831907221243787848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P05LogPositive.lo = N3.frac (468495355145) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G016082P05LogPositive.hi = N3.frac (234247677573) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G016082P05LogValue.lo = N3.frac (468495355145) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G016082P05LogValue.hi = N3.frac (234247677573) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468495355145 : Int) * 549755813888 = (468495355145 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G016082P05LogPositive.lo = q11EdgeS000G016082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234247677573 : Int) * 274877906944 = (234247677573 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G016082P05LogPositive.hi = q11EdgeS000G016082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P05AtanMagnitude : Rat := ((3828089472073962107293 : Rat) / 72455697325000000000)
def q11EdgeS000G016082P05AtanReduced : Rat := ((72455697325000000000 : Rat) / 3828089472073962107293)
def q11EdgeS000G016082P05AtanRatio : Rat := ((72455697325000000000 : Rat) / 3828089472073962107293)
def q11EdgeS000G016082P05AtanDown : Rat := ((20810872443 : Rat) / 1099511627776)
def q11EdgeS000G016082P05AtanUp : Rat := ((5202718111 : Rat) / 274877906944)
def q11EdgeS000G016082P05AtanIndex : Nat := 0
theorem q11EdgeS000G016082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P05AtanArgument = q11EdgeS000G016082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P05AtanArgument = N3.frac (3828089472073962107293) (72455697325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt5 : (0 : Int) * 72455697325000000000 ≤ (3828089472073962107293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828089472073962107293 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P05AtanMagnitude = N3.frac (3828089472073962107293) (72455697325000000000) := rfl
  have hInt8 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828089472073962107293 : Int) * 72455697325000000000 = (3828089472073962107293 : Int) * 72455697325000000000 := rfl
  have hBridge11 : q11EdgeS000G016082P05AtanArgument = q11EdgeS000G016082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P05AtanMagnitude = q11EdgeS000G016082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P05AtanMagnitude = N3.frac (3828089472073962107293) (72455697325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt5 : (1 : Int) * 72455697325000000000 < (3828089472073962107293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3755633774748962107292 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 72455697325000000000 * (3828089472073962107293 : Int) = (72455697325000000000 : Int) * 1 * (3828089472073962107293 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P05AtanMagnitude) = N3.frac (72455697325000000000) (3828089472073962107293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P05AtanReduced = N3.frac (72455697325000000000) (3828089472073962107293) := rfl
  have hInt14 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (72455697325000000000 : Int) * 3828089472073962107293 = (72455697325000000000 : Int) * 3828089472073962107293 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P05AtanMagnitude) = q11EdgeS000G016082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P05AtanIndex_exact : atIdx q11EdgeS000G016082P05AtanReduced = q11EdgeS000G016082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P05AtanReduced = N3.frac (72455697325000000000) (3828089472073962107293) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828089472073962107293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828089472073962107292 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (72455697325000000000 : Int) * 8 < (1 : Int) * 3828089472073962107293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3248443893473962107292 rfl
  have hBridge13 : q11EdgeS000G016082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P05AtanIndex]
theorem q11EdgeS000G016082P05AtanRatio_exact : (q11EdgeS000G016082P05AtanReduced - (q11EdgeS000G016082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P05AtanReduced * ((q11EdgeS000G016082P05AtanIndex : Rat) / 4)) = q11EdgeS000G016082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P05AtanReduced = N3.frac (72455697325000000000) (3828089472073962107293) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((72455697325000000000 : Int) * 1 - (0 : Int) * 3828089472073962107293) * (3828089472073962107293 : Int) = (72455697325000000000 : Int) * 3828089472073962107293 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P05AtanReduced - ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (72455697325000000000) (3828089472073962107293) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72455697325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828089472073962107293 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P05AtanReduced * ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P05AtanReduced * ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (72455697325000000000 : Int) * 1 * (3828089472073962107293 : Int) = (72455697325000000000 : Int) * 3828089472073962107293 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P05AtanReduced - ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P05AtanReduced * ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (72455697325000000000) (3828089472073962107293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P05AtanRatio = N3.frac (72455697325000000000) (3828089472073962107293) := rfl
  have hInt35 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828089472073962107293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (72455697325000000000 : Int) * 3828089472073962107293 = (72455697325000000000 : Int) * 3828089472073962107293 := rfl
  have hBridge38 : ((q11EdgeS000G016082P05AtanReduced - ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P05AtanReduced * ((q11EdgeS000G016082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P05AtanDown_exact : rdn q11EdgeS000G016082P05AtanRatio = q11EdgeS000G016082P05AtanDown := by
  have hBridge1 : q11EdgeS000G016082P05AtanRatio = N3.frac (72455697325000000000) (3828089472073962107293) := rfl
  have hInt2 : 0 < (3828089472073962107293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20810872443 : Int) * 3828089472073962107293 ≤ (72455697325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3733482822709896973201 rfl
  have hInt4 : (72455697325000000000 : Int) * 1099511627776 < ((20810872443 : Int)+1) * 3828089472073962107293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94606649364065134091 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P05AtanRatio) = N3.frac (20810872443) 1099511627776 := root129_rdn_cert (20810872443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20810872443 : Int) * 1099511627776 = (20810872443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P05AtanRatio) = q11EdgeS000G016082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P05AtanUp_exact : rup q11EdgeS000G016082P05AtanRatio = q11EdgeS000G016082P05AtanUp := by
  have hBridge1 : q11EdgeS000G016082P05AtanRatio = N3.frac (72455697325000000000) (3828089472073962107293) := rfl
  have hInt2 : 0 < (3828089472073962107293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20810872444 : Int)-1) * 3828089472073962107293 < (72455697325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3733482822709896973200 rfl
  have hInt4 : (72455697325000000000 : Int) * 1099511627776 ≤ (20810872444 : Int) * 3828089472073962107293 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94606649364065134092 rfl
  have hBridge5 : (rup q11EdgeS000G016082P05AtanRatio) = N3.frac (20810872444) 1099511627776 := root129_rup_cert (20810872444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P05AtanUp = N3.frac (5202718111) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20810872444 : Int) * 274877906944 = (5202718111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P05AtanRatio) = q11EdgeS000G016082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P05AtanH0 : Rat := ((994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G016082P05AtanH1 : Rat := ((822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G016082P05AtanH2 : Rat := ((136012420595459167763614174636325780848455962553933788534559742963931996357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G016082P05AtanH3 : Rat := ((16072039834943277325146840794712501610493077320471 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G016082P05AtanH4 : Rat := ((13294286184054371570673695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P05AtanP1 : Rat := ((433092411838816788249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082P05AtanP2 : Rat := ((187569037192363292123685360926367704486001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082P05AtanP3 : Rat := ((81234726703925346326399608258199695522051806092957108201802249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082P05AtanP4 : Rat := ((35182143713270163952582332236574746891986166084380487452190421205382877259604972001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082P05AtanP5 : Rat := ((15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082P05AtanP6 : Rat := ((6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082P05AtanH6_exact : hsum (-q11EdgeS000G016082P05AtanDown ^ 2) 6 0 = q11EdgeS000G016082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge8 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (-433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P05AtanH5_exact : hsum (-q11EdgeS000G016082P05AtanDown ^ 2) 5 1 = q11EdgeS000G016082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge8 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (-433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-433092411838816788249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH6)) = q11EdgeS000G016082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P05AtanDown ^ 2) 5 0 q11EdgeS000G016082P05AtanH6 q11EdgeS000G016082P05AtanH5 q11EdgeS000G016082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be2417cafc13ac3c : q11EdgeS000G016082P05AtanH4 = N3.frac (13294286184054371570673695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanH4_exact : hsum (-q11EdgeS000G016082P05AtanDown ^ 2) 4 2 = q11EdgeS000G016082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge8 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (-433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P05AtanH4 = N3.frac (13294286184054371570673695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be2417cafc13ac3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-433092411838816788249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-433092411838816788249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH5) = N3.frac (-433092411838816788249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-433092411838816788249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294286184054371570673695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH5)) = N3.frac (13294286184054371570673695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294286184054371570673695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294286184054371570673695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH5)) = q11EdgeS000G016082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P05AtanDown ^ 2) 4 1 q11EdgeS000G016082P05AtanH5 q11EdgeS000G016082P05AtanH4 q11EdgeS000G016082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f717526c9622369 : q11EdgeS000G016082P05AtanH3 = N3.frac (16072039834943277325146840794712501610493077320471) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanH3_exact : hsum (-q11EdgeS000G016082P05AtanDown ^ 2) 3 3 = q11EdgeS000G016082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge8 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (-433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P05AtanH3 = N3.frac (16072039834943277325146840794712501610493077320471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f717526c9622369
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P05AtanH4 = N3.frac (13294286184054371570673695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be2417cafc13ac3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-433092411838816788249 : Int) * (13294286184054371570673695 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-639739385236396441956052166658800817454378895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH4) = N3.frac (-639739385236396441956052166658800817454378895) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-639739385236396441956052166658800817454378895 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072039834943277325146840794712501610493077320471 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH4)) = N3.frac (16072039834943277325146840794712501610493077320471) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072039834943277325146840794712501610493077320471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072039834943277325146840794712501610493077320471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH4)) = q11EdgeS000G016082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P05AtanDown ^ 2) 3 2 q11EdgeS000G016082P05AtanH4 q11EdgeS000G016082P05AtanH3 q11EdgeS000G016082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2025afa3c435368a : q11EdgeS000G016082P05AtanH2 = N3.frac (136012420595459167763614174636325780848455962553933788534559742963931996357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanH2_exact : hsum (-q11EdgeS000G016082P05AtanDown ^ 2) 2 4 = q11EdgeS000G016082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge8 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (-433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P05AtanH2 = N3.frac (136012420595459167763614174636325780848455962553933788534559742963931996357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2025afa3c435368a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P05AtanH3 = N3.frac (16072039834943277325146840794712501610493077320471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f717526c9622369
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-433092411838816788249 : Int) * (16072039834943277325146840794712501610493077320471 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-6960678495285122859946584175788974052059501097774248160786907119945279 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH3) = N3.frac (-6960678495285122859946584175788974052059501097774248160786907119945279) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-6960678495285122859946584175788974052059501097774248160786907119945279 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136012420595459167763614174636325780848455962553933788534559742963931996357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH3)) = N3.frac (136012420595459167763614174636325780848455962553933788534559742963931996357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136012420595459167763614174636325780848455962553933788534559742963931996357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136012420595459167763614174636325780848455962553933788534559742963931996357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH3)) = q11EdgeS000G016082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P05AtanDown ^ 2) 2 3 q11EdgeS000G016082P05AtanH3 q11EdgeS000G016082P05AtanH2 q11EdgeS000G016082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_983a68554177246e : q11EdgeS000G016082P05AtanH1 = N3.frac (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanH1_exact : hsum (-q11EdgeS000G016082P05AtanDown ^ 2) 1 5 = q11EdgeS000G016082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge8 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (-433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P05AtanH1 = N3.frac (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_983a68554177246e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P05AtanH2 = N3.frac (136012420595459167763614174636325780848455962553933788534559742963931996357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2025afa3c435368a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-433092411838816788249 : Int) * (136012420595459167763614174636325780848455962553933788534559742963931996357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-58905947275722968424652340183918698621969207547147766711001187842949738274512759759625508408893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH2) = N3.frac (-58905947275722968424652340183918698621969207547147766711001187842949738274512759759625508408893) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-58905947275722968424652340183918698621969207547147766711001187842949738274512759759625508408893 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH2)) = N3.frac (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH2)) = q11EdgeS000G016082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P05AtanDown ^ 2) 1 4 q11EdgeS000G016082P05AtanH2 q11EdgeS000G016082P05AtanH1 q11EdgeS000G016082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01f5b0ad6aec0c94 : q11EdgeS000G016082P05AtanH0 = N3.frac (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanH0_exact : hsum (-q11EdgeS000G016082P05AtanDown ^ 2) 0 6 = q11EdgeS000G016082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge8 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (-433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P05AtanH0 = N3.frac (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01f5b0ad6aec0c94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P05AtanH1 = N3.frac (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_983a68554177246e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-433092411838816788249 : Int) * (822178290987723212816809399854725808026175333484669873129478015448025745210723073479561526945355081 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-118693059668463190351290603858175274375904578586884148749889012379466590209117040444038994379563042086159770591097747723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH1) = N3.frac (-118693059668463190351290603858175274375904578586884148749889012379466590209117040444038994379563042086159770591097747723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-118693059668463190351290603858175274375904578586884148749889012379466590209117040444038994379563042086159770591097747723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH1)) = N3.frac (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P05AtanDown ^ 2)) * q11EdgeS000G016082P05AtanH1)) = q11EdgeS000G016082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P05AtanDown ^ 2) 0 5 q11EdgeS000G016082P05AtanH1 q11EdgeS000G016082P05AtanH0 q11EdgeS000G016082P05AtanH1_exact hBridge33
theorem q11EdgeS000G016082P05AtanP0_exact : (q11EdgeS000G016082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d696af19df4f808 : q11EdgeS000G016082P05AtanP1 = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanP1_exact : (q11EdgeS000G016082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P05AtanP1 = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d696af19df4f808
  have hBridge2 : q11EdgeS000G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge10 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (433092411838816788249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05AtanP0 * (q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (433092411838816788249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (433092411838816788249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P05AtanP0 * (q11EdgeS000G016082P05AtanDown ^ 2)) = q11EdgeS000G016082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05AtanDown ^ 2) 0 q11EdgeS000G016082P05AtanP0 q11EdgeS000G016082P05AtanP1 q11EdgeS000G016082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_59ca28ad1a68a8e0 : q11EdgeS000G016082P05AtanP2 = N3.frac (187569037192363292123685360926367704486001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanP2_exact : (q11EdgeS000G016082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P05AtanP2 = N3.frac (187569037192363292123685360926367704486001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59ca28ad1a68a8e0
  have hBridge2 : q11EdgeS000G016082P05AtanP1 = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d696af19df4f808
  have hBridge3 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge10 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (433092411838816788249 : Int) * (433092411838816788249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (187569037192363292123685360926367704486001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05AtanP1 * (q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (187569037192363292123685360926367704486001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187569037192363292123685360926367704486001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (187569037192363292123685360926367704486001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P05AtanP1 * (q11EdgeS000G016082P05AtanDown ^ 2)) = q11EdgeS000G016082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05AtanDown ^ 2) 1 q11EdgeS000G016082P05AtanP1 q11EdgeS000G016082P05AtanP2 q11EdgeS000G016082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8ad9fa1b2a5e321 : q11EdgeS000G016082P05AtanP3 = N3.frac (81234726703925346326399608258199695522051806092957108201802249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanP3_exact : (q11EdgeS000G016082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P05AtanP3 = N3.frac (81234726703925346326399608258199695522051806092957108201802249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8ad9fa1b2a5e321
  have hBridge2 : q11EdgeS000G016082P05AtanP2 = N3.frac (187569037192363292123685360926367704486001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59ca28ad1a68a8e0
  have hBridge3 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge10 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (187569037192363292123685360926367704486001 : Int) * (433092411838816788249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (81234726703925346326399608258199695522051806092957108201802249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05AtanP2 * (q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (81234726703925346326399608258199695522051806092957108201802249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81234726703925346326399608258199695522051806092957108201802249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (81234726703925346326399608258199695522051806092957108201802249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P05AtanP2 * (q11EdgeS000G016082P05AtanDown ^ 2)) = q11EdgeS000G016082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05AtanDown ^ 2) 2 q11EdgeS000G016082P05AtanP2 q11EdgeS000G016082P05AtanP3 q11EdgeS000G016082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53c146372f45024d : q11EdgeS000G016082P05AtanP4 = N3.frac (35182143713270163952582332236574746891986166084380487452190421205382877259604972001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanP4_exact : (q11EdgeS000G016082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P05AtanP4 = N3.frac (35182143713270163952582332236574746891986166084380487452190421205382877259604972001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53c146372f45024d
  have hBridge2 : q11EdgeS000G016082P05AtanP3 = N3.frac (81234726703925346326399608258199695522051806092957108201802249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8ad9fa1b2a5e321
  have hBridge3 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge10 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81234726703925346326399608258199695522051806092957108201802249 : Int) * (433092411838816788249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (35182143713270163952582332236574746891986166084380487452190421205382877259604972001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05AtanP3 * (q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (35182143713270163952582332236574746891986166084380487452190421205382877259604972001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35182143713270163952582332236574746891986166084380487452190421205382877259604972001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (35182143713270163952582332236574746891986166084380487452190421205382877259604972001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P05AtanP3 * (q11EdgeS000G016082P05AtanDown ^ 2)) = q11EdgeS000G016082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05AtanDown ^ 2) 3 q11EdgeS000G016082P05AtanP3 q11EdgeS000G016082P05AtanP4 q11EdgeS000G016082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9dcd5737c5599fc : q11EdgeS000G016082P05AtanP5 = N3.frac (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanP5_exact : (q11EdgeS000G016082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P05AtanP5 = N3.frac (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9dcd5737c5599fc
  have hBridge2 : q11EdgeS000G016082P05AtanP4 = N3.frac (35182143713270163952582332236574746891986166084380487452190421205382877259604972001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53c146372f45024d
  have hBridge3 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge10 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35182143713270163952582332236574746891986166084380487452190421205382877259604972001 : Int) * (433092411838816788249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05AtanP4 * (q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P05AtanP4 * (q11EdgeS000G016082P05AtanDown ^ 2)) = q11EdgeS000G016082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05AtanDown ^ 2) 4 q11EdgeS000G016082P05AtanP4 q11EdgeS000G016082P05AtanP5 q11EdgeS000G016082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57940eafbec9754c : q11EdgeS000G016082P05AtanP6 = N3.frac (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanP6_exact : (q11EdgeS000G016082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P05AtanP6 = N3.frac (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_57940eafbec9754c
  have hBridge2 : q11EdgeS000G016082P05AtanP5 = N3.frac (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9dcd5737c5599fc
  have hBridge3 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20810872443 : Int) * (20810872443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (433092411838816788249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P05AtanDown ^ 2) = (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanDown) := pow_two q11EdgeS000G016082P05AtanDown
  have hBridge10 : (q11EdgeS000G016082P05AtanDown ^ 2) = N3.frac (433092411838816788249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15237119474440040793869197631883946569590531284886705503463529560476210545941158524741005611350390816249 : Int) * (433092411838816788249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P05AtanP5 * (q11EdgeS000G016082P05AtanDown ^ 2)) = N3.frac (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P05AtanP5 * (q11EdgeS000G016082P05AtanDown ^ 2)) = q11EdgeS000G016082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P05AtanDown ^ 2) 5 q11EdgeS000G016082P05AtanP5 q11EdgeS000G016082P05AtanP6 q11EdgeS000G016082P05AtanP5_exact hBridge19
def q11EdgeS000G016082P05AtanSeries : QI := ⟨((325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Rat) / (5005 * 2 ^ 520)), ((325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G016082P05AtanShifted : QI := ⟨((325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Rat) / (5005 * 2 ^ 520)), ((325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G016082P05AtanPositive : QI := ⟨((508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673 : Rat) / (95462799072265625 * 2 ^ 520)), ((508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G016082P05AtanValue : QI := ⟨((1706300438335 : Rat) / 1099511627776), ((1706300438337 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2f49c20f282b9ffb : q11EdgeS000G016082P05AtanSeries.lo = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_254a57f14c24bd37 : q11EdgeS000G016082P05AtanSeries.hi = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanSeries_exact : atser q11EdgeS000G016082P05AtanRatio = q11EdgeS000G016082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P05AtanRatio q11EdgeS000G016082P05AtanDown q11EdgeS000G016082P05AtanUp q11EdgeS000G016082P05AtanH0 q11EdgeS000G016082P05AtanP6 q11EdgeS000G016082P05AtanSeries
    q11EdgeS000G016082P05AtanDown_exact q11EdgeS000G016082P05AtanUp_exact q11EdgeS000G016082P05AtanH0_exact q11EdgeS000G016082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P05AtanDown = N3.frac (20810872443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P05AtanUp = N3.frac (5202718111) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G016082P05AtanH0 = N3.frac (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01f5b0ad6aec0c94
  have hBridge7 : q11EdgeS000G016082P05AtanP6 = N3.frac (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_57940eafbec9754c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20810872443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20810872443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (20810872443 : Int) * (994047510003791343827177590617301396342560825660664168291053963255769867886274742891969422018473502060736561438916687202037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (20686995932970668102774948275044732988170820074792843208965809327345435704344225704777396570682887640961486218731727713465722576766391 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanH0) = N3.frac (20686995932970668102774948275044732988170820074792843208965809327345435704344225704777396570682887640961486218731727713465722576766391) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20810872443 : Int) * (6599080822661441762071250687466009499406671137549161771772210412170402744909408150729950727445687055864958950595931701458001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (137332629241454768284937953534331182590378517226785313273923348939834706304246760615465521928547252530101875754283073473782415932766443 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanP6) = N3.frac (137332629241454768284937953534331182590378517226785313273923348939834706304246760615465521928547252530101875754283073473782415932766443) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137332629241454768284937953534331182590378517226785313273923348939834706304246760615465521928547252530101875754283073473782415932766443 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (137332629241454768284937953534331182590378517226785313273923348939834706304246760615465521928547252530101875754283073473782415932766443 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanP6) / (13 : Rat)) = N3.frac (137332629241454768284937953534331182590378517226785313273923348939834706304246760615465521928547252530101875754283073473782415932766443) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((20686995932970668102774948275044732988170820074792843208965809327345435704344225704777396570682887640961486218731727713465722576766391 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (137332629241454768284937953534331182590378517226785313273923348939834706304246760615465521928547252530101875754283073473782415932766443 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanH0) - ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanP6) / (13 : Rat))) = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((20686995932970668102774948275044732988170820074792843208965809327345435704344225704777396570682887640961486218731727713465722576766391 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (137332629241454768284937953534331182590378517226785313273923348939834706304246760615465521928547252530101875754283073473782415932766443 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (325117565677203848595282974620018849343751860727201887107537611358974254909382846077560069853757483813363211409797396708225274264791443758748214999735135181163 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanH0) + ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanP6) / (13 : Rat))) = N3.frac (325117565677203848595282974620018849343751860727201887107537611358974254909382846077560069853757483813363211409797396708225274264791443758748214999735135181163) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5202718111 : Int) * 1099511627776 - (20810872443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082P05AtanUp - q11EdgeS000G016082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((325117565677203848595282974620018849343751860727201887107537611358974254909382846077560069853757483813363211409797396708225274264791443758748214999735135181163 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanH0) + ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P05AtanUp - q11EdgeS000G016082P05AtanDown)) = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P05AtanSeries.lo = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f49c20f282b9ffb
  have hBridge52 : q11EdgeS000G016082P05AtanSeries.hi = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_254a57f14c24bd37
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanH0) - ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanP6) / (13 : Rat))) = q11EdgeS000G016082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanH0) + ((q11EdgeS000G016082P05AtanDown * q11EdgeS000G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P05AtanUp - q11EdgeS000G016082P05AtanDown)) = q11EdgeS000G016082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8951bc8039d23a36 : q11EdgeS000G016082P05AtanShifted.lo = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b43d7f639f83eb0 : q11EdgeS000G016082P05AtanShifted.hi = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanShifted_exact : atanS q11EdgeS000G016082P05AtanReduced = q11EdgeS000G016082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P05AtanReduced q11EdgeS000G016082P05AtanRatio q11EdgeS000G016082P05AtanIndex q11EdgeS000G016082P05AtanSeries q11EdgeS000G016082P05AtanShifted
    q11EdgeS000G016082P05AtanIndex_exact q11EdgeS000G016082P05AtanRatio_exact q11EdgeS000G016082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P05AtanSeries.lo = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f49c20f282b9ffb
  have hBridge5 : q11EdgeS000G016082P05AtanSeries.hi = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_254a57f14c24bd37
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P05AtanSeries.lo) = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P05AtanSeries.hi) = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P05AtanShifted.lo = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8951bc8039d23a36
  have hBridge17 : q11EdgeS000G016082P05AtanShifted.hi = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b43d7f639f83eb0
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P05AtanSeries.lo) = q11EdgeS000G016082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P05AtanSeries.hi) = q11EdgeS000G016082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cae1913bc7416e79 : q11EdgeS000G016082P05AtanPositive.lo = N3.frac (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2ad293c33dcbf58 : q11EdgeS000G016082P05AtanPositive.hi = N3.frac (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P05AtanPositive_exact : atanP q11EdgeS000G016082P05AtanMagnitude = q11EdgeS000G016082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P05AtanMagnitude q11EdgeS000G016082P05AtanReduced q11EdgeS000G016082P05AtanShifted q11EdgeS000G016082P05AtanPositive
    q11EdgeS000G016082P05AtanReduced_exact q11EdgeS000G016082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P05AtanMagnitude = N3.frac (3828089472073962107293) (72455697325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt7 : (1 : Int) * 72455697325000000000 < (3828089472073962107293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3755633774748962107292 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P05AtanShifted.lo = N3.frac (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8951bc8039d23a36
  have hBridge24 : q11EdgeS000G016082P05AtanShifted.hi = N3.frac (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b43d7f639f83eb0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (325117565692828200089614515738083743478866658087473620811575791969024335492307831630352996782459615859195988725452330498487914412383160877023052867693117512043 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P05AtanShifted.hi) = N3.frac (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (325117565677203848595177228495502929172172458502980452096943019900709630218161925098876397129903213807689302957912415323777095820460645792173402539466905020053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P05AtanShifted.lo) = N3.frac (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P05AtanPositive.lo = N3.frac (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cae1913bc7416e79
  have hBridge46 : q11EdgeS000G016082P05AtanPositive.hi = N3.frac (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2ad293c33dcbf58
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P05AtanShifted.hi) = q11EdgeS000G016082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P05AtanShifted.lo) = q11EdgeS000G016082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P05AtanValue_exact : atanI q11EdgeS000G016082P05AtanArgument = q11EdgeS000G016082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P05AtanArgument q11EdgeS000G016082P05AtanMagnitude q11EdgeS000G016082P05AtanPositive q11EdgeS000G016082P05AtanValue
    q11EdgeS000G016082P05AtanMagnitude_exact q11EdgeS000G016082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P05AtanArgument = N3.frac (3828089472073962107293) (72455697325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt7 : (0 : Int) * 72455697325000000000 ≤ (3828089472073962107293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828089472073962107293 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P05AtanPositive.lo = N3.frac (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cae1913bc7416e79
  have hBridge10 : q11EdgeS000G016082P05AtanPositive.hi = N3.frac (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2ad293c33dcbf58
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1706300438335 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 196429950618420974277697837547920893978512139180068044768930797618719501804587762680000373337588652389205083604635695246462287203069211428478744510307137528901416527748661248 rfl
  have hInt13 : (508496051854846713781625588475721416118245801926141475330635092591199754145374312329152507635988519990692504239498089872480209919797244535748767793980160562925553707399468673 : Int) * 1099511627776 < ((1706300438335 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131236449231982826910622451104521781158373729628842740658346668327703491215520160263814962904234353741598673476533067861560360177173916416159441101389400071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P05AtanPositive.lo) = N3.frac (1706300438335) 1099511627776 := root129_rdn_cert (1706300438335 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1706300438337 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 196429952422003714578001779421941377789283584224879457595843959516695401801251746182628417122723027682077907611046691072976269782384812163863056294107734207319828135344603135 rfl
  have hInt17 : (508496051855144724637878889485185013766206564585843759215555529092919377982067010437149175664530458265146434393751407997134297724366649506319124910737985784896966986532170111 : Int) * 1099511627776 ≤ (1706300438337 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131236447428400086610318509230501297347602284584031327831433506429727591218856176761186919119099978448725849470122072035046377597858315680775129317588803392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G016082P05AtanPositive.hi) = N3.frac (1706300438337) 1099511627776 := root129_rup_cert (1706300438337 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P05AtanValue.lo = N3.frac (1706300438335) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082P05AtanValue.hi = N3.frac (1706300438337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706300438335 : Int) * 1099511627776 = (1706300438335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P05AtanPositive.lo) = q11EdgeS000G016082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706300438337 : Int) * 1099511627776 = (1706300438337 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P05AtanPositive.hi) = q11EdgeS000G016082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P05 : EV := ⟨⟨((-916635402883 : Rat) / 1099511627776), ((-916635402881 : Rat) / 1099511627776)⟩, ⟨((468495355145 : Rat) / 1099511627776), ((234247677573 : Rat) / 549755813888)⟩, ⟨((1706300438335 : Rat) / 1099511627776), ((1706300438337 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082P05AtU_exact : edge q11EdgeS000G016082P05U q11EdgeS000G016082Y = q11EdgeS000G016082P05 := by
  refine q11Edge082_exact q11EdgeS000G016082P05U q11EdgeS000G016082Y q11EdgeS000G016082P05LogArgument q11EdgeS000G016082P05AtanArgument q11EdgeS000G016082P05LogValue q11EdgeS000G016082P05AtanValue q11EdgeS000G016082P05
    q11EdgeS000G016082P05LogArgument_exact q11EdgeS000G016082P05AtanArgument_exact q11EdgeS000G016082P05LogValue_exact q11EdgeS000G016082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P05U = N3.frac (3828089472073962107293) (2500400436915760722500) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (2500400436915760722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500400436915760722499 rfl
  have hInt18 : (0 : Int) * 2500400436915760722500 ≤ (3828089472073962107293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828089472073962107293 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P05LogValue.lo = N3.frac (468495355145) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G016082P05LogValue.hi = N3.frac (234247677573) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468495355145 : Int) * (1099511627776 : Int) = (468495355145 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.lo) = N3.frac (468495355145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (234247677573 : Int) * (549755813888 : Int) = (234247677573 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.hi) = N3.frac (234247677573) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P05AtanValue.lo = N3.frac (1706300438335) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082P05AtanValue.hi = N3.frac (1706300438337) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468495355145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631016272631 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631016272631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828089472073962107293 : Int) * (-631016272631 : Int) * (2749219354485069672985300828160000 : Int) = (-2415586749966084134091962961397883 : Int) * 2500400436915760722500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2415586749966084134091962961397883) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1706300438335 : Int) * (8591310482765842728079065088 : Int) = (386347462829736209230859375 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.lo) = N3.frac (386347462829736209230859375) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2415586749966084134091962961397883 : Int) * 8591310482765842728079065088 + (386347462829736209230859375 : Int) * 2749219354485069672985300828160000) * (2749219354485069672985300828160000 : Int) = (-2291955561860568547138087961397883 : Int) * 2749219354485069672985300828160000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.lo)) = N3.frac (-2291955561860568547138087961397883) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((234247677573 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315508136315 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315508136315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274921935448506967298530082816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828089472073962107293 : Int) * (-315508136315 : Int) * (274921935448506967298530082816000 : Int) = (-241558674996225604461988899929059 : Int) * 2500400436915760722500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.hi) - (1 : Rat))) = N3.frac (-241558674996225604461988899929059) (274921935448506967298530082816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1706300438337 : Int) * (8591310482765842728079065088 : Int) = (386347462830189057339140625 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.hi) = N3.frac (386347462830189057339140625) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274921935448506967298530082816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274921935448506967298530082816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-241558674996225604461988899929059 : Int) * 8591310482765842728079065088 + (386347462830189057339140625 : Int) * 274921935448506967298530082816000) * (274921935448506967298530082816000 : Int) = (-229195556185659554627136399929059 : Int) * 274921935448506967298530082816000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.hi)) = N3.frac (-229195556185659554627136399929059) (274921935448506967298530082816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749219354485069672985300828160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-916635402883 : Int) * 2749219354485069672985300828160000 ≤ (-2291955561860568547138087961397883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592646292579805272539361854881792 rfl
  have hInt80 : (-2291955561860568547138087961397883 : Int) * 1099511627776 < ((-916635402883 : Int)+1) * 2749219354485069672985300828160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2156573061905264400445938973278207 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.lo))) = N3.frac (-916635402883) 1099511627776 := root129_rdn_cert (-916635402883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274921935448506967298530082816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-916635402881 : Int)-1) * 274921935448506967298530082816000 < (-229195556185659554627136399929059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221178758822185800860793061769215 rfl
  have hInt84 : (-229195556185659554627136399929059 : Int) * 1099511627776 ≤ (-916635402881 : Int) * 274921935448506967298530082816000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53743176626321166437737021046784 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.hi))) = N3.frac (-916635402881) 1099511627776 := root129_rup_cert (-916635402881 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P05.g.lo = N3.frac (-916635402883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-916635402883 : Int) * 1099511627776 = (-916635402883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.lo))) = q11EdgeS000G016082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P05.g.hi = N3.frac (-916635402881) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-916635402881 : Int) * 1099511627776 = (-916635402881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P05AtanValue.hi))) = q11EdgeS000G016082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P05.l.lo = N3.frac (468495355145) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468495355145 : Int) * 1099511627776 = (468495355145 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.lo) = q11EdgeS000G016082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P05.l.hi = N3.frac (234247677573) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (234247677573 : Int) * 549755813888 = (234247677573 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P05LogValue.hi) = q11EdgeS000G016082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P05.a.lo = N3.frac (1706300438335) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706300438335 : Int) * 1099511627776 = (1706300438335 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082P05AtanValue.lo = q11EdgeS000G016082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P05.a.hi = N3.frac (1706300438337) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706300438337 : Int) * 1099511627776 = (1706300438337 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082P05AtanValue.hi = q11EdgeS000G016082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P05_exact : edge (q11EdgeS000G016082X - pinnedEdge 5) q11EdgeS000G016082Y = q11EdgeS000G016082P05 := by
  rw [q11EdgeS000G016082P05U_exact]
  exact q11EdgeS000G016082P05AtU_exact

end Li2Lean.P0.Q11Data
end
