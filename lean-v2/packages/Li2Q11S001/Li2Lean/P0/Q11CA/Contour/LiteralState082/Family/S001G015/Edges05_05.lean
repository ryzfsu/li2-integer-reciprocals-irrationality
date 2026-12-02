/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082P05U : Rat := ((3823850146389160425533 : Rat) / 2504535557560319522500)
def q11EdgeS001G015082P05LogArgument : Rat := ((14681292235545582635990639192437025638334089 : Rat) / 6272698359083980584078981032294628006250000)
def q11EdgeS001G015082P05AtanArgument : Rat := ((3823850146389160425533 : Rat) / 243848915325000000000)
theorem q11EdgeS001G015082P05U_exact : q11EdgeS001G015082X - pinnedEdge 5 = q11EdgeS001G015082P05U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (28 : Int) * 5009071115120639045000) * (2504535557560319522500 : Int) = (3823850146389160425533 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 5) = N3.frac (3823850146389160425533) (2504535557560319522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P05U = N3.frac (3823850146389160425533) (2504535557560319522500) := rfl
  have hInt9 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3823850146389160425533 : Int) * 2504535557560319522500 = (3823850146389160425533 : Int) * 2504535557560319522500 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 5) = q11EdgeS001G015082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P05LogArgument_exact : q11EdgeS001G015082P05U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P05LogArgument := by
  have hBridge1 : q11EdgeS001G015082P05U = N3.frac (3823850146389160425533) (2504535557560319522500) := rfl
  have hInt2 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3823850146389160425533 : Int) * (3823850146389160425533 : Int) * (6272698359083980584078981032294628006250000 : Int) = (14621829942040403616135014192437025638334089 : Int) * 2504535557560319522500 * 2504535557560319522500 := rfl
  have hBridge6 : (q11EdgeS001G015082P05U * q11EdgeS001G015082P05U) = N3.frac (14621829942040403616135014192437025638334089) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05U ^ 2) = (q11EdgeS001G015082P05U * q11EdgeS001G015082P05U) := pow_two q11EdgeS001G015082P05U
  have hBridge8 : (q11EdgeS001G015082P05U ^ 2) = N3.frac (14621829942040403616135014192437025638334089) (6272698359083980584078981032294628006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14621829942040403616135014192437025638334089 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 6272698359083980584078981032294628006250000) * (6272698359083980584078981032294628006250000 : Int) = (14681292235545582635990639192437025638334089 : Int) * 6272698359083980584078981032294628006250000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P05U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (14681292235545582635990639192437025638334089) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P05LogArgument = N3.frac (14681292235545582635990639192437025638334089) (6272698359083980584078981032294628006250000) := rfl
  have hInt23 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14681292235545582635990639192437025638334089 : Int) * 6272698359083980584078981032294628006250000 = (14681292235545582635990639192437025638334089 : Int) * 6272698359083980584078981032294628006250000 := rfl
  have hBridge26 : ((q11EdgeS001G015082P05U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P05AtanArgument_exact : q11EdgeS001G015082P05U / q11EdgeS001G015082Y = q11EdgeS001G015082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P05U = N3.frac (3823850146389160425533) (2504535557560319522500) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3823850146389160425533 : Int) * 1001814223024127809 * (243848915325000000000 : Int) = (3823850146389160425533 : Int) * 2504535557560319522500 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P05U / q11EdgeS001G015082Y) = N3.frac (3823850146389160425533) (243848915325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P05AtanArgument = N3.frac (3823850146389160425533) (243848915325000000000) := rfl
  have hInt10 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3823850146389160425533 : Int) * 243848915325000000000 = (3823850146389160425533 : Int) * 243848915325000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P05U / q11EdgeS001G015082Y) = q11EdgeS001G015082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P05LogK : Int := 1
def q11EdgeS001G015082P05LogDown : Rat := ((1286707139391 : Rat) / 1099511627776)
def q11EdgeS001G015082P05LogUp : Rat := ((20104799053 : Rat) / 17179869184)
def q11EdgeS001G015082P05LogY : Rat := ((187195511615 : Rat) / 2386218767167)
theorem q11EdgeS001G015082P05LogK_exact : logRed q11EdgeS001G015082P05LogArgument = q11EdgeS001G015082P05LogK := by
  have hBridge1 : q11EdgeS001G015082P05LogArgument = N3.frac (14681292235545582635990639192437025638334089) (6272698359083980584078981032294628006250000) := rfl
  have hInt2 : (6272698359083980584078981032294628006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-53245825148380290051905616898599908151191 : Int) * 14681292235545582635990639192437025638334089 + (124622207952031928241014241671636443964349 : Int) * 6272698359083980584078981032294628006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P05LogArgument.num = (14681292235545582635990639192437025638334089 : Int) ∧ q11EdgeS001G015082P05LogArgument.den = (6272698359083980584078981032294628006250000 : Nat) := N3.canonical hInt2 (-53245825148380290051905616898599908151191) (124622207952031928241014241671636443964349) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14681292235545582635990639192437025638334089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14681292235545582635990639192437025638334089 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14681292235545582635990639192437025638334089 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6272698359083980584078981032294628006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6272698359083980584078981032294628006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6272698359083980584078981032294628006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12545396718167961168157962064589256012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14681292235545582635990639192437025638334089 : Int) * 1 * (12545396718167961168157962064589256012500000 : Int) = (14681292235545582635990639192437025638334089 : Int) * 6272698359083980584078981032294628006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P05LogArgument / pow2z (1 : Int)) = N3.frac (14681292235545582635990639192437025638334089) (12545396718167961168157962064589256012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12545396718167961168157962064589256012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12545396718167961168157962064589256012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14681292235545582635990639192437025638334089 : Int) * 3 ≤ (4 : Int) * 12545396718167961168157962064589256012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6137710166035096764659930681045947134997733 rfl
  have hBridge42 : (q11EdgeS001G015082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12545396718167961168157962064589256012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12545396718167961168157962064589256012499999 rfl
  have hInt45 : (2 : Int) * 12545396718167961168157962064589256012500000 ≤ (14681292235545582635990639192437025638334089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18953083270300825571655993448132564890002267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14681292235545582635990639192437025638334089 : Int) - (Nat.log2 6272698359083980584078981032294628006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G015082P05LogDown_exact : rdn (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK) = q11EdgeS001G015082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogArgument = N3.frac (14681292235545582635990639192437025638334089) (6272698359083980584078981032294628006250000) := rfl
  have hInt10 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12545396718167961168157962064589256012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14681292235545582635990639192437025638334089 : Int) * 1 * (12545396718167961168157962064589256012500000 : Int) = (14681292235545582635990639192437025638334089 : Int) * 6272698359083980584078981032294628006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK) = N3.frac (14681292235545582635990639192437025638334089) (12545396718167961168157962064589256012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12545396718167961168157962064589256012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286707139391 : Int) * 12545396718167961168157962064589256012500000 ≤ (14681292235545582635990639192437025638334089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736818597086495827198186739737322912556064 rfl
  have hInt18 : (14681292235545582635990639192437025638334089 : Int) * 1099511627776 < ((1286707139391 : Int)+1) * 12545396718167961168157962064589256012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11808578121081465340959775324851933099943935 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK)) = N3.frac (1286707139391) 1099511627776 := root129_rdn_cert (1286707139391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P05LogDown = N3.frac (1286707139391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286707139391 : Int) * 1099511627776 = (1286707139391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK)) = q11EdgeS001G015082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P05LogUp_exact : rup (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK) = q11EdgeS001G015082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogArgument = N3.frac (14681292235545582635990639192437025638334089) (6272698359083980584078981032294628006250000) := rfl
  have hInt10 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12545396718167961168157962064589256012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14681292235545582635990639192437025638334089 : Int) * 1 * (12545396718167961168157962064589256012500000 : Int) = (14681292235545582635990639192437025638334089 : Int) * 6272698359083980584078981032294628006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK) = N3.frac (14681292235545582635990639192437025638334089) (12545396718167961168157962064589256012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12545396718167961168157962064589256012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286707139392 : Int)-1) * 12545396718167961168157962064589256012500000 < (14681292235545582635990639192437025638334089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736818597086495827198186739737322912556063 rfl
  have hInt18 : (14681292235545582635990639192437025638334089 : Int) * 1099511627776 ≤ (1286707139392 : Int) * 12545396718167961168157962064589256012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11808578121081465340959775324851933099943936 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK)) = N3.frac (1286707139392) 1099511627776 := root129_rup_cert (1286707139392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P05LogUp = N3.frac (20104799053) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286707139392 : Int) * 17179869184 = (20104799053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P05LogArgument / pow2z q11EdgeS001G015082P05LogK)) = q11EdgeS001G015082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P05LogY_exact : logCoordinate q11EdgeS001G015082P05LogDown = q11EdgeS001G015082P05LogY := by
  have hBridge1 : q11EdgeS001G015082P05LogDown = N3.frac (1286707139391) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1286707139391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187195511615 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P05LogDown - (1 : Rat)) = N3.frac (187195511615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1286707139391 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386218767167 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P05LogDown + (1 : Rat)) = N3.frac (2386218767167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187195511615 : Int) * 1099511627776 * (2386218767167 : Int) = (187195511615 : Int) * 1099511627776 * (2386218767167 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P05LogDown - (1 : Rat)) / (q11EdgeS001G015082P05LogDown + (1 : Rat))) = N3.frac (187195511615) (2386218767167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P05LogDown = ((q11EdgeS001G015082P05LogDown - (1 : Rat)) / (q11EdgeS001G015082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P05LogDown = N3.frac (187195511615) (2386218767167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt23 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187195511615 : Int) * 2386218767167 = (187195511615 : Int) * 2386218767167 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P05LogDown = q11EdgeS001G015082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P05LogH0 : Rat := ((593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876 : Rat) / 592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451)
def q11EdgeS001G015082P05LogH1 : Rat := ((34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473 : Rat) / 104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059)
def q11EdgeS001G015082P05LogH2 : Rat := ((18357383793974508959278963473243302303628626218797033773737451319219652490656 : Rat) / 91383279803928980878876004884702663093318493267313728171923274923471925132655)
def q11EdgeS001G015082P05LogH3 : Rat := ((3225228349362916015485153649153837935256982993092079 : Rat) / 22468509462192249682262847290644591258094203442262453)
def q11EdgeS001G015082P05LogH4 : Rat := ((62949819488699185328438804 : Rat) / 563709960473219738363383011)
def q11EdgeS001G015082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P05LogP1 : Rat := ((35042159568801599908225 : Rat) / 5694040004779997357205889)
def q11EdgeS001G015082P05LogP2 : Rat := ((1227952947245353530412071773706466328422650625 : Rat) / 32422091576034992326497615138015283200713136280321)
def q11EdgeS001G015082P05LogP3 : Rat := ((43030123120351891429088453544226776354240833323717579450011238890625 : Rat) / 184612686472583799755305060373136693117815137913765107418026818027216010369)
def q11EdgeS001G015082P05LogP4 : Rat := ((1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625 : Rat) / 1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041)
def q11EdgeS001G015082P05LogP5 : Rat := ((52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625 : Rat) / 5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449)
def q11EdgeS001G015082P05LogP6 : Rat := ((1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625 : Rat) / 34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161)
theorem q11EdgeS001G015082P05LogH6_exact : hsum (q11EdgeS001G015082P05LogY ^ 2) 6 0 = q11EdgeS001G015082P05LogH6 := by
  have hBridge1 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt2 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge6 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge8 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P05LogH5_exact : hsum (q11EdgeS001G015082P05LogY ^ 2) 5 1 = q11EdgeS001G015082P05LogH5 := by
  have hBridge1 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt2 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge6 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge8 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35042159568801599908225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5694040004779997357205889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH6)) = q11EdgeS001G015082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 5 0 q11EdgeS001G015082P05LogH6 q11EdgeS001G015082P05LogH5 q11EdgeS001G015082P05LogH6_exact hBridge32
theorem q11EdgeS001G015082P05LogH4_exact : hsum (q11EdgeS001G015082P05LogY ^ 2) 4 2 = q11EdgeS001G015082P05LogH4 := by
  have hBridge1 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt2 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge6 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge8 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogH4 = N3.frac (62949819488699185328438804) (563709960473219738363383011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62634440052579970929264779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35042159568801599908225 : Int) * (1 : Int) * (62634440052579970929264779 : Int) = (35042159568801599908225 : Int) * 5694040004779997357205889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH5) = N3.frac (35042159568801599908225) (62634440052579970929264779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62634440052579970929264779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563709960473219738363383011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62634440052579970929264779 + (35042159568801599908225 : Int) * 9) * (563709960473219738363383011 : Int) = (62949819488699185328438804 : Int) * 9 * 62634440052579970929264779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH5)) = N3.frac (62949819488699185328438804) (563709960473219738363383011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563709960473219738363383011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563709960473219738363383011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62949819488699185328438804 : Int) * 563709960473219738363383011 = (62949819488699185328438804 : Int) * 563709960473219738363383011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH5)) = q11EdgeS001G015082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 4 1 q11EdgeS001G015082P05LogH5 q11EdgeS001G015082P05LogH4 q11EdgeS001G015082P05LogH5_exact hBridge32
theorem q11EdgeS001G015082P05LogH3_exact : hsum (q11EdgeS001G015082P05LogY ^ 2) 3 3 = q11EdgeS001G015082P05LogH3 := by
  have hBridge1 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt2 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge6 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge8 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogH3 = N3.frac (3225228349362916015485153649153837935256982993092079) (22468509462192249682262847290644591258094203442262453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P05LogH4 = N3.frac (62949819488699185328438804) (563709960473219738363383011) := rfl
  have hInt19 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563709960473219738363383011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3209787066027464240323263898663513036870600491751779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35042159568801599908225 : Int) * (62949819488699185328438804 : Int) * (3209787066027464240323263898663513036870600491751779 : Int) = (2205897619350253594555678641474985483768928762900 : Int) * 5694040004779997357205889 * 563709960473219738363383011 := rfl
  have hBridge23 : ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH4) = N3.frac (2205897619350253594555678641474985483768928762900) (3209787066027464240323263898663513036870600491751779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3209787066027464240323263898663513036870600491751779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22468509462192249682262847290644591258094203442262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3209787066027464240323263898663513036870600491751779 + (2205897619350253594555678641474985483768928762900 : Int) * 7) * (22468509462192249682262847290644591258094203442262453 : Int) = (3225228349362916015485153649153837935256982993092079 : Int) * 7 * 3209787066027464240323263898663513036870600491751779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH4)) = N3.frac (3225228349362916015485153649153837935256982993092079) (22468509462192249682262847290644591258094203442262453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22468509462192249682262847290644591258094203442262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22468509462192249682262847290644591258094203442262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3225228349362916015485153649153837935256982993092079 : Int) * 22468509462192249682262847290644591258094203442262453 = (3225228349362916015485153649153837935256982993092079 : Int) * 22468509462192249682262847290644591258094203442262453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH4)) = q11EdgeS001G015082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 3 2 q11EdgeS001G015082P05LogH4 q11EdgeS001G015082P05LogH3 q11EdgeS001G015082P05LogH4_exact hBridge32
theorem q11EdgeS001G015082P05LogH2_exact : hsum (q11EdgeS001G015082P05LogY ^ 2) 2 4 = q11EdgeS001G015082P05LogH2 := by
  have hBridge1 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt2 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge6 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge8 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogH2 = N3.frac (18357383793974508959278963473243302303628626218797033773737451319219652490656) (91383279803928980878876004884702663093318493267313728171923274923471925132655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P05LogH3 = N3.frac (3225228349362916015485153649153837935256982993092079) (22468509462192249682262847290644591258094203442262453) := rfl
  have hInt19 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22468509462192249682262847290644591258094203442262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18276655960785796175775200976940532618663698653462745634384654984694385026531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35042159568801599908225 : Int) * (3225228349362916015485153649153837935256982993092079 : Int) * (18276655960785796175775200976940532618663698653462745634384654984694385026531 : Int) = (16145566637742556700752499260553936992985513066857627870559266905053492825 : Int) * 5694040004779997357205889 * 22468509462192249682262847290644591258094203442262453 := rfl
  have hBridge23 : ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH3) = N3.frac (16145566637742556700752499260553936992985513066857627870559266905053492825) (18276655960785796175775200976940532618663698653462745634384654984694385026531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18276655960785796175775200976940532618663698653462745634384654984694385026531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91383279803928980878876004884702663093318493267313728171923274923471925132655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18276655960785796175775200976940532618663698653462745634384654984694385026531 + (16145566637742556700752499260553936992985513066857627870559266905053492825 : Int) * 5) * (91383279803928980878876004884702663093318493267313728171923274923471925132655 : Int) = (18357383793974508959278963473243302303628626218797033773737451319219652490656 : Int) * 5 * 18276655960785796175775200976940532618663698653462745634384654984694385026531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH3)) = N3.frac (18357383793974508959278963473243302303628626218797033773737451319219652490656) (91383279803928980878876004884702663093318493267313728171923274923471925132655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91383279803928980878876004884702663093318493267313728171923274923471925132655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91383279803928980878876004884702663093318493267313728171923274923471925132655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18357383793974508959278963473243302303628626218797033773737451319219652490656 : Int) * 91383279803928980878876004884702663093318493267313728171923274923471925132655 = (18357383793974508959278963473243302303628626218797033773737451319219652490656 : Int) * 91383279803928980878876004884702663093318493267313728171923274923471925132655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH3)) = q11EdgeS001G015082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 2 3 q11EdgeS001G015082P05LogH3 q11EdgeS001G015082P05LogH2 q11EdgeS001G015082P05LogH3_exact hBridge32
theorem q11EdgeS001G015082P05LogH1_exact : hsum (q11EdgeS001G015082P05LogY ^ 2) 1 5 = q11EdgeS001G015082P05LogH1 := by
  have hBridge1 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt2 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge6 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge8 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogH1 = N3.frac (34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473) (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P05LogH2 = N3.frac (18357383793974508959278963473243302303628626218797033773737451319219652490656) (91383279803928980878876004884702663093318493267313728171923274923471925132655) := rfl
  have hInt19 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91383279803928980878876004884702663093318493267313728171923274923471925132655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35042159568801599908225 : Int) * (18357383793974508959278963473243302303628626218797033773737451319219652490656 : Int) * (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) = (128656474434837451408000024188956551038668252748279755273172701581731466842361611922346848454009120 : Int) * 5694040004779997357205889 * 91383279803928980878876004884702663093318493267313728171923274923471925132655 := rfl
  have hBridge23 : ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH2) = N3.frac (128656474434837451408000024188956551038668252748279755273172701581731466842361611922346848454009120) (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 + (128656474434837451408000024188956551038668252748279755273172701581731466842361611922346848454009120 : Int) * 3) * (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) = (34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473 : Int) * 3 * 104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH2)) = N3.frac (34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473) (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473 : Int) * 104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 = (34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473 : Int) * 104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH2)) = q11EdgeS001G015082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 1 4 q11EdgeS001G015082P05LogH2 q11EdgeS001G015082P05LogH1 q11EdgeS001G015082P05LogH2_exact hBridge32
theorem q11EdgeS001G015082P05LogH0_exact : hsum (q11EdgeS001G015082P05LogY ^ 2) 0 6 = q11EdgeS001G015082P05LogH0 := by
  have hBridge1 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt2 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge6 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge8 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P05LogH0 = N3.frac (593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876) (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P05LogH1 = N3.frac (34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473) (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059) := rfl
  have hInt19 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35042159568801599908225 : Int) * (34817993205873211467350796408587244963281865218777976391183850752059713633703172728489779220885489473 : Int) * (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) = (1220097673785659051173920669824809979437831617121559415318180531900197481278564845178101027641408770234962548028791003615425 : Int) * 5694040004779997357205889 * 104068010194315122047828389153194865236729590898089089907732034151433946500582433349702297117294441059 := rfl
  have hBridge23 : ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH1) = N3.frac (1220097673785659051173920669824809979437831617121559415318180531900197481278564845178101027641408770234962548028791003615425) (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 + (1220097673785659051173920669824809979437831617121559415318180531900197481278564845178101027641408770234962548028791003615425 : Int) * 1) * (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) = (593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876 : Int) * 1 * 592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH1)) = N3.frac (593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876) (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876 : Int) * 592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 = (593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876 : Int) * 592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P05LogY ^ 2) * q11EdgeS001G015082P05LogH1)) = q11EdgeS001G015082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 0 5 q11EdgeS001G015082P05LogH1 q11EdgeS001G015082P05LogH0 q11EdgeS001G015082P05LogH1_exact hBridge32
theorem q11EdgeS001G015082P05LogP0_exact : (q11EdgeS001G015082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P05LogP0 := by
  have hBridge1 : q11EdgeS001G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P05LogP1_exact : (q11EdgeS001G015082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P05LogP1 := by
  have hBridge1 : q11EdgeS001G015082P05LogP1 = N3.frac (35042159568801599908225) (5694040004779997357205889) := rfl
  have hBridge2 : q11EdgeS001G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt4 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge8 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge10 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35042159568801599908225 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 1 * 5694040004779997357205889 := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogP0 * (q11EdgeS001G015082P05LogY ^ 2)) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35042159568801599908225 : Int) * 5694040004779997357205889 = (35042159568801599908225 : Int) * 5694040004779997357205889 := rfl
  have hBridge19 : (q11EdgeS001G015082P05LogP0 * (q11EdgeS001G015082P05LogY ^ 2)) = q11EdgeS001G015082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 0 q11EdgeS001G015082P05LogP0 q11EdgeS001G015082P05LogP1 q11EdgeS001G015082P05LogP0_exact hBridge19
theorem q11EdgeS001G015082P05LogP2_exact : (q11EdgeS001G015082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P05LogP2 := by
  have hBridge1 : q11EdgeS001G015082P05LogP2 = N3.frac (1227952947245353530412071773706466328422650625) (32422091576034992326497615138015283200713136280321) := rfl
  have hBridge2 : q11EdgeS001G015082P05LogP1 = N3.frac (35042159568801599908225) (5694040004779997357205889) := rfl
  have hBridge3 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt4 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge8 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge10 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge9.trans hBridge8
  have hInt11 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32422091576034992326497615138015283200713136280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35042159568801599908225 : Int) * (35042159568801599908225 : Int) * (32422091576034992326497615138015283200713136280321 : Int) = (1227952947245353530412071773706466328422650625 : Int) * 5694040004779997357205889 * 5694040004779997357205889 := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogP1 * (q11EdgeS001G015082P05LogY ^ 2)) = N3.frac (1227952947245353530412071773706466328422650625) (32422091576034992326497615138015283200713136280321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32422091576034992326497615138015283200713136280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32422091576034992326497615138015283200713136280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1227952947245353530412071773706466328422650625 : Int) * 32422091576034992326497615138015283200713136280321 = (1227952947245353530412071773706466328422650625 : Int) * 32422091576034992326497615138015283200713136280321 := rfl
  have hBridge19 : (q11EdgeS001G015082P05LogP1 * (q11EdgeS001G015082P05LogY ^ 2)) = q11EdgeS001G015082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 1 q11EdgeS001G015082P05LogP1 q11EdgeS001G015082P05LogP2 q11EdgeS001G015082P05LogP1_exact hBridge19
theorem q11EdgeS001G015082P05LogP3_exact : (q11EdgeS001G015082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P05LogP3 := by
  have hBridge1 : q11EdgeS001G015082P05LogP3 = N3.frac (43030123120351891429088453544226776354240833323717579450011238890625) (184612686472583799755305060373136693117815137913765107418026818027216010369) := rfl
  have hBridge2 : q11EdgeS001G015082P05LogP2 = N3.frac (1227952947245353530412071773706466328422650625) (32422091576034992326497615138015283200713136280321) := rfl
  have hBridge3 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt4 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge8 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge10 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge9.trans hBridge8
  have hInt11 : (32422091576034992326497615138015283200713136280321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184612686472583799755305060373136693117815137913765107418026818027216010369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1227952947245353530412071773706466328422650625 : Int) * (35042159568801599908225 : Int) * (184612686472583799755305060373136693117815137913765107418026818027216010369 : Int) = (43030123120351891429088453544226776354240833323717579450011238890625 : Int) * 32422091576034992326497615138015283200713136280321 * 5694040004779997357205889 := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogP2 * (q11EdgeS001G015082P05LogY ^ 2)) = N3.frac (43030123120351891429088453544226776354240833323717579450011238890625) (184612686472583799755305060373136693117815137913765107418026818027216010369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184612686472583799755305060373136693117815137913765107418026818027216010369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184612686472583799755305060373136693117815137913765107418026818027216010369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43030123120351891429088453544226776354240833323717579450011238890625 : Int) * 184612686472583799755305060373136693117815137913765107418026818027216010369 = (43030123120351891429088453544226776354240833323717579450011238890625 : Int) * 184612686472583799755305060373136693117815137913765107418026818027216010369 := rfl
  have hBridge19 : (q11EdgeS001G015082P05LogP2 * (q11EdgeS001G015082P05LogY ^ 2)) = q11EdgeS001G015082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 2 q11EdgeS001G015082P05LogP2 q11EdgeS001G015082P05LogP3 q11EdgeS001G015082P05LogP2_exact hBridge19
theorem q11EdgeS001G015082P05LogP4_exact : (q11EdgeS001G015082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P05LogP4 := by
  have hBridge1 : q11EdgeS001G015082P05LogP4 = N3.frac (1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625) (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041) := rfl
  have hBridge2 : q11EdgeS001G015082P05LogP3 = N3.frac (43030123120351891429088453544226776354240833323717579450011238890625) (184612686472583799755305060373136693117815137913765107418026818027216010369) := rfl
  have hBridge3 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt4 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge8 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge10 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge9.trans hBridge8
  have hInt11 : (184612686472583799755305060373136693117815137913765107418026818027216010369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43030123120351891429088453544226776354240833323717579450011238890625 : Int) * (35042159568801599908225 : Int) * (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 : Int) = (1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625 : Int) * 184612686472583799755305060373136693117815137913765107418026818027216010369 * 5694040004779997357205889 := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogP3 * (q11EdgeS001G015082P05LogY ^ 2)) = N3.frac (1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625) (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625 : Int) * 1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 = (1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625 : Int) * 1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 := rfl
  have hBridge19 : (q11EdgeS001G015082P05LogP3 * (q11EdgeS001G015082P05LogY ^ 2)) = q11EdgeS001G015082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 3 q11EdgeS001G015082P05LogP3 q11EdgeS001G015082P05LogP4 q11EdgeS001G015082P05LogP3_exact hBridge19
theorem q11EdgeS001G015082P05LogP5_exact : (q11EdgeS001G015082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P05LogP5 := by
  have hBridge1 : q11EdgeS001G015082P05LogP5 = N3.frac (52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625) (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449) := rfl
  have hBridge2 : q11EdgeS001G015082P05LogP4 = N3.frac (1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625) (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041) := rfl
  have hBridge3 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt4 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge8 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge10 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge9.trans hBridge8
  have hInt11 : (1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1507868440648549990512913672682412310640015934735150270135851046001596704319943550812890625 : Int) * (35042159568801599908225 : Int) * (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 : Int) = (52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625 : Int) * 1051192022164799212604327163163584497340702938364536261694262971226605520207903367168710071891863041 * 5694040004779997357205889 := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogP4 * (q11EdgeS001G015082P05LogY ^ 2)) = N3.frac (52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625) (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625 : Int) * 5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 = (52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625 : Int) * 5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 := rfl
  have hBridge19 : (q11EdgeS001G015082P05LogP4 * (q11EdgeS001G015082P05LogY ^ 2)) = q11EdgeS001G015082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 4 q11EdgeS001G015082P05LogP4 q11EdgeS001G015082P05LogP5 q11EdgeS001G015082P05LogP4_exact hBridge19
theorem q11EdgeS001G015082P05LogP6_exact : (q11EdgeS001G015082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P05LogP6 := by
  have hBridge1 : q11EdgeS001G015082P05LogP6 = N3.frac (1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625) (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161) := rfl
  have hBridge2 : q11EdgeS001G015082P05LogP5 = N3.frac (52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625) (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449) := rfl
  have hBridge3 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hInt4 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge8 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge10 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge9.trans hBridge8
  have hInt11 : (5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52838966505966533379017658614620490997314591988832456548855031437690142252319527003724158603950043749146962890625 : Int) * (35042159568801599908225 : Int) * (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 : Int) = (1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625 : Int) * 5985529426911948396401197569075829943006990130396524878015198349389314247194721632351584667283063563081023873777726426648449 * 5694040004779997357205889 := rfl
  have hBridge15 : (q11EdgeS001G015082P05LogP5 * (q11EdgeS001G015082P05LogY ^ 2)) = N3.frac (1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625) (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625 : Int) * 34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 = (1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625 : Int) * 34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 := rfl
  have hBridge19 : (q11EdgeS001G015082P05LogP5 * (q11EdgeS001G015082P05LogY ^ 2)) = q11EdgeS001G015082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05LogY ^ 2) 5 q11EdgeS001G015082P05LogP5 q11EdgeS001G015082P05LogP6 q11EdgeS001G015082P05LogP5_exact hBridge19
def q11EdgeS001G015082P05LogPositive : QI := ⟨((58436804403 : Rat) / 68719476736), ((467494435225 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P05LogPositive_exact : logPos q11EdgeS001G015082P05LogArgument q11EdgeS001G015082P05LogK = q11EdgeS001G015082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P05LogArgument q11EdgeS001G015082P05LogK q11EdgeS001G015082P05LogDown q11EdgeS001G015082P05LogUp q11EdgeS001G015082P05LogY q11EdgeS001G015082P05LogH0 q11EdgeS001G015082P05LogP6 q11EdgeS001G015082P05LogPositive
    q11EdgeS001G015082P05LogDown_exact q11EdgeS001G015082P05LogUp_exact q11EdgeS001G015082P05LogY_exact q11EdgeS001G015082P05LogH0_exact q11EdgeS001G015082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P05LogDown = N3.frac (1286707139391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P05LogUp = N3.frac (20104799053) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G015082P05LogY = N3.frac (187195511615) (2386218767167) := rfl
  have hBridge7 : q11EdgeS001G015082P05LogH0 = N3.frac (593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876) (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451) := rfl
  have hBridge8 : q11EdgeS001G015082P05LogP6 = N3.frac (1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625) (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1286707139391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286707139390 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2386218767167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386218767166 rfl
  have hInt15 : (0 : Int) * 2386218767167 ≤ (187195511615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187195511615 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G015082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187195511615 : Int) * (593787510938068550294892480008331974337129854526377522338822817121442307953556006447984983088664701515256326052023707241811876 : Int) * (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 : Int) = (111154356900649150852393756916575863398802073608755763806852028627883974424072300285586787795119711707339673683173830983239954647402939740 : Int) * 2386218767167 * 592567413264282891243718559338507164357692022909255962923504636589542110472277441602806882061023292745021363503994916238196451 := rfl
  have hBridge21 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0) = N3.frac (111154356900649150852393756916575863398802073608755763806852028627883974424072300285586787795119711707339673683173830983239954647402939740) (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (111154356900649150852393756916575863398802073608755763806852028627883974424072300285586787795119711707339673683173830983239954647402939740 : Int) * (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 : Int) = (222308713801298301704787513833151726797604147217511527613704057255767948848144600571173575590239423414679347366347661966479909294805879480 : Int) * 1 * 1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) = N3.frac (222308713801298301704787513833151726797604147217511527613704057255767948848144600571173575590239423414679347366347661966479909294805879480) (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81326735788265582993813245030155991676180163358299985941942101978819157949451857573318824960030282123188239121706247013614208299723244521995764208008791084685887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187195511615 : Int) * (1851591495752642397437221638334823017576539558194133232062106016733657907575681691222233423695718242928330536687656721625162480712890625 : Int) * (81326735788265582993813245030155991676180163358299985941942101978819157949451857573318824960030282123188239121706247013614208299723244521995764208008791084685887 : Int) = (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375 : Int) * 2386218767167 * 34081844006624525489161467680916125563883460308537355523369900479211336522617988602065847746928429697263876796197864949843957393156862904405515516161 := rfl
  have hBridge31 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) = N3.frac (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375) (81326735788265582993813245030155991676180163358299985941942101978819157949451857573318824960030282123188239121706247013614208299723244521995764208008791084685887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2386218767167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (187195511615 : Int) * (187195511615 : Int) * (5694040004779997357205889 : Int) = (35042159568801599908225 : Int) * 2386218767167 * 2386218767167 := rfl
  have hBridge36 : (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) = N3.frac (35042159568801599908225) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G015082P05LogY ^ 2) = (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogY) := pow_two q11EdgeS001G015082P05LogY
  have hBridge38 : (q11EdgeS001G015082P05LogY ^ 2) = N3.frac (35042159568801599908225) (5694040004779997357205889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5694040004779997357205889 - (35042159568801599908225 : Int) * 1) * (5694040004779997357205889 : Int) = (5658997845211195757297664 : Int) * 1 * 5694040004779997357205889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2)) = N3.frac (5658997845211195757297664) (5694040004779997357205889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81326735788265582993813245030155991676180163358299985941942101978819157949451857573318824960030282123188239121706247013614208299723244521995764208008791084685887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5694040004779997357205889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80826236239560308038758150757057567485238528699772283944733533823040132535277880563267653612079575229842124010552724238606987897697914983345516335119933439475712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5658997845211195757297664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375 : Int) * 5694040004779997357205889 * (80826236239560308038758150757057567485238528699772283944733533823040132535277880563267653612079575229842124010552724238606987897697914983345516335119933439475712 : Int) = (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375 : Int) * 81326735788265582993813245030155991676180163358299985941942101978819157949451857573318824960030282123188239121706247013614208299723244521995764208008791084685887 * (5658997845211195757297664 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))) = N3.frac (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375) (80826236239560308038758150757057567485238528699772283944733533823040132535277880563267653612079575229842124010552724238606987897697914983345516335119933439475712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80826236239560308038758150757057567485238528699772283944733533823040132535277880563267653612079575229842124010552724238606987897697914983345516335119933439475712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375 : Int) * (40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 : Int) = (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375 : Int) * 1 * 80826236239560308038758150757057567485238528699772283944733533823040132535277880563267653612079575229842124010552724238606987897697914983345516335119933439475712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2)))) = N3.frac (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375) (40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G015082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G015082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G015082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G015082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((20104799053 : Int) * 1099511627776 - (1286707139391 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G015082P05LogUp - q11EdgeS001G015082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286707139391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1286707139391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1286707139391 : Int) = (1 : Int) * 1099511627776 * (1286707139391 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G015082P05LogUp - q11EdgeS001G015082P05LogDown) / q11EdgeS001G015082P05LogDown) = N3.frac (1) (1286707139391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((222308713801298301704787513833151726797604147217511527613704057255767948848144600571173575590239423414679347366347661966479909294805879480 : Int) * 40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 - (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375 : Int) * 1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317) * (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) = (209674088728858479335075338226731805220052893125760449672824938598766947740148755706334285848611357463017767482322461696161617407518697039655103147220821011979745 : Int) * 1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 * 40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) = N3.frac (209674088728858479335075338226731805220052893125760449672824938598766947740148755706334285848611357463017767482322461696161617407518697039655103147220821011979745) (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G015082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((209674088728858479335075338226731805220052893125760449672824938598766947740148755706334285848611357463017767482322461696161617407518697039655103147220821011979745 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248) * (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 : Int) = (540770517276188369902781737903490508681979518755031458963963952518765201680206927884514314854592347302610060672155125058036111765289311583992846011352195806924086017729395803733 : Int) * 1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) + ((q11EdgeS001G015082P05LogK : Rat) * L2.lo)) = N3.frac (540770517276188369902781737903490508681979518755031458963963952518765201680206927884514314854592347302610060672155125058036111765289311583992846011352195806924086017729395803733) (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((222308713801298301704787513833151726797604147217511527613704057255767948848144600571173575590239423414679347366347661966479909294805879480 : Int) * 40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 + (346609617349398993076400869432235691445718460017436835867339457256826843199020118520734440411673040569857690593073427460115924834552130472412109375 : Int) * 1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317) * (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) = (209674088728881355569820398560274847677435420681395867091186089429934192144327706277985421176433725936084937903000072303740760253731064690694183587832000211198495 : Int) * 1413995482342835323897916439997449900763808902319995084560568695049705534256189196832234674598438169676495813297580116305344564620774724317 * 40413118119780154019379075378528783742619264349886141972366766911520066267638940281633826806039787614921062005276362119303493948848957491672758167559966719737856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) = N3.frac (209674088728881355569820398560274847677435420681395867091186089429934192144327706277985421176433725936084937903000072303740760253731064690694183587832000211198495) (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286707139391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((209674088728881355569820398560274847677435420681395867091186089429934192144327706277985421176433725936084937903000072303740760253731064690694183587832000211198495 : Int) * 1286707139391 + (1 : Int) * 1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248) * (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) = (209674088729917825219459519315654921209566372130514417219119194482105865245366619534785086718574816875988510190392268300411741120371505224890678279351988424417823 : Int) * 1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 * 1286707139391 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) + ((q11EdgeS001G015082P05LogUp - q11EdgeS001G015082P05LogDown) / q11EdgeS001G015082P05LogDown)) = N3.frac (209674088729917825219459519315654921209566372130514417219119194482105865245366619534785086718574816875988510190392268300411741120371505224890678279351988424417823) (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G015082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((209674088729917825219459519315654921209566372130514417219119194482105865245366619534785086718574816875988510190392268300411741120371505224890678279351988424417823 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248) * (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 : Int) = (540770517276693505384481592748001474540511942009161544627664386062392540180375712567995036832205579172433830714893619738222630796349972964366128650113326621315832071200712571307 : Int) * 1333632897952745082639509487491449863506435723546242685088103308080162186832085029293916284599312991292395046174119949937015300312015597225201019529478901751349248 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) + ((q11EdgeS001G015082P05LogUp - q11EdgeS001G015082P05LogDown) / q11EdgeS001G015082P05LogDown)) + ((q11EdgeS001G015082P05LogK : Rat) * L2.hi)) = N3.frac (540770517276693505384481592748001474540511942009161544627664386062392540180375712567995036832205579172433830714893619738222630796349972964366128650113326621315832071200712571307) (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934988870448 : Int) * 635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 ≤ (540770517276188369902781737903490508681979518755031458963963952518765201680206927884514314854592347302610060672155125058036111765289311583992846011352195806924086017729395803733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496905980714253507703351292855856542682238935441574959342465259209998826401316132317985109894302360093500107056450000293735908728678401673955800793982875862689575647454647287808 rfl
  have hInt114 : (540770517276188369902781737903490508681979518755031458963963952518765201680206927884514314854592347302610060672155125058036111765289311583992846011352195806924086017729395803733 : Int) * 1099511627776 < ((934988870448 : Int)+1) * 635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139019740431731658197598894584753324178358543208633840538565447233865131400543260465139949519279960736079745130763873539450860905575861834459907523525297961310424352545352712191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) + ((q11EdgeS001G015082P05LogK : Rat) * L2.lo))) = N3.frac (934988870448) 1099511627776 := root129_rdn_cert (934988870448 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934988870450 : Int)-1) * 635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 < (540770517276693505384481592748001474540511942009161544627664386062392540180375712567995036832205579172433830714893619738222630796349972964366128650113326621315832071200712571307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416382595299489601353572555212192706444006859740951160652041418621269766677002298656082455026773573212427629377032201593259237227791230810311626246815932629761010088866041823231 rfl
  have hInt118 : (540770517276693505384481592748001474540511942009161544627664386062392540180375712567995036832205579172433830714893619738222630796349972964366128650113326621315832071200712571307 : Int) * 1099511627776 ≤ (934988870450 : Int) * 635925721145985165900950187440609866860597478650208799881030706443863957801859392783125059413582320829579852187213873833186769634254263508415708317508173824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219543125846495564547377632228417160416590618909257639228989287822594191124857094127042604386808747617152222810181672239927532406463032698104082070692241194238989911133958176768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) + ((q11EdgeS001G015082P05LogUp - q11EdgeS001G015082P05LogDown) / q11EdgeS001G015082P05LogDown)) + ((q11EdgeS001G015082P05LogK : Rat) * L2.hi))) = N3.frac (934988870450) 1099511627776 := root129_rup_cert (934988870450 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G015082P05LogPositive.lo = N3.frac (58436804403) (68719476736) := rfl
  have hBridge121 : q11EdgeS001G015082P05LogPositive.hi = N3.frac (467494435225) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934988870448 : Int) * 68719476736 = (58436804403 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) + ((q11EdgeS001G015082P05LogK : Rat) * L2.lo))) = q11EdgeS001G015082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934988870450 : Int) * 549755813888 = (467494435225 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P05LogY * q11EdgeS001G015082P05LogP6) / ((1 : Rat) - (q11EdgeS001G015082P05LogY ^ 2))))) + ((q11EdgeS001G015082P05LogUp - q11EdgeS001G015082P05LogDown) / q11EdgeS001G015082P05LogDown)) + ((q11EdgeS001G015082P05LogK : Rat) * L2.hi))) = q11EdgeS001G015082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G015082P05LogValue : QI := ⟨((58436804403 : Rat) / 68719476736), ((467494435225 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P05LogValue_exact : logI q11EdgeS001G015082P05LogArgument = q11EdgeS001G015082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P05LogArgument q11EdgeS001G015082P05LogK q11EdgeS001G015082P05LogPositive q11EdgeS001G015082P05LogValue q11EdgeS001G015082P05LogK_exact q11EdgeS001G015082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P05LogArgument = N3.frac (14681292235545582635990639192437025638334089) (6272698359083980584078981032294628006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6272698359083980584078981032294628006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6272698359083980584078981032294628006249999 rfl
  have hInt7 : (0 : Int) * 6272698359083980584078981032294628006250000 < (14681292235545582635990639192437025638334089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14681292235545582635990639192437025638334088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P05LogPositive.lo = N3.frac (58436804403) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G015082P05LogPositive.hi = N3.frac (467494435225) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G015082P05LogValue.lo = N3.frac (58436804403) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G015082P05LogValue.hi = N3.frac (467494435225) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (58436804403 : Int) * 68719476736 = (58436804403 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G015082P05LogPositive.lo = q11EdgeS001G015082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467494435225 : Int) * 549755813888 = (467494435225 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G015082P05LogPositive.hi = q11EdgeS001G015082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P05AtanMagnitude : Rat := ((3823850146389160425533 : Rat) / 243848915325000000000)
def q11EdgeS001G015082P05AtanReduced : Rat := ((243848915325000000000 : Rat) / 3823850146389160425533)
def q11EdgeS001G015082P05AtanRatio : Rat := ((243848915325000000000 : Rat) / 3823850146389160425533)
def q11EdgeS001G015082P05AtanDown : Rat := ((70116429137 : Rat) / 1099511627776)
def q11EdgeS001G015082P05AtanUp : Rat := ((35058214569 : Rat) / 549755813888)
def q11EdgeS001G015082P05AtanIndex : Nat := 0
theorem q11EdgeS001G015082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P05AtanArgument = q11EdgeS001G015082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P05AtanArgument = N3.frac (3823850146389160425533) (243848915325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt5 : (0 : Int) * 243848915325000000000 ≤ (3823850146389160425533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823850146389160425533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P05AtanMagnitude = N3.frac (3823850146389160425533) (243848915325000000000) := rfl
  have hInt8 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3823850146389160425533 : Int) * 243848915325000000000 = (3823850146389160425533 : Int) * 243848915325000000000 := rfl
  have hBridge11 : q11EdgeS001G015082P05AtanArgument = q11EdgeS001G015082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P05AtanMagnitude = q11EdgeS001G015082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P05AtanMagnitude = N3.frac (3823850146389160425533) (243848915325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt5 : (1 : Int) * 243848915325000000000 < (3823850146389160425533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3580001231064160425532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (243848915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 243848915325000000000 * (3823850146389160425533 : Int) = (243848915325000000000 : Int) * 1 * (3823850146389160425533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P05AtanMagnitude) = N3.frac (243848915325000000000) (3823850146389160425533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P05AtanReduced = N3.frac (243848915325000000000) (3823850146389160425533) := rfl
  have hInt14 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (243848915325000000000 : Int) * 3823850146389160425533 = (243848915325000000000 : Int) * 3823850146389160425533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P05AtanMagnitude) = q11EdgeS001G015082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P05AtanIndex_exact : atIdx q11EdgeS001G015082P05AtanReduced = q11EdgeS001G015082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P05AtanReduced = N3.frac (243848915325000000000) (3823850146389160425533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3823850146389160425533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3823850146389160425532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (243848915325000000000 : Int) * 8 < (1 : Int) * 3823850146389160425533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873058823789160425532 rfl
  have hBridge13 : q11EdgeS001G015082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P05AtanIndex]
theorem q11EdgeS001G015082P05AtanRatio_exact : (q11EdgeS001G015082P05AtanReduced - (q11EdgeS001G015082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P05AtanReduced * ((q11EdgeS001G015082P05AtanIndex : Rat) / 4)) = q11EdgeS001G015082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P05AtanReduced = N3.frac (243848915325000000000) (3823850146389160425533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((243848915325000000000 : Int) * 1 - (0 : Int) * 3823850146389160425533) * (3823850146389160425533 : Int) = (243848915325000000000 : Int) * 3823850146389160425533 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P05AtanReduced - ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (243848915325000000000) (3823850146389160425533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243848915325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3823850146389160425533 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P05AtanReduced * ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P05AtanReduced * ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (243848915325000000000 : Int) * 1 * (3823850146389160425533 : Int) = (243848915325000000000 : Int) * 3823850146389160425533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P05AtanReduced - ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P05AtanReduced * ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (243848915325000000000) (3823850146389160425533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P05AtanRatio = N3.frac (243848915325000000000) (3823850146389160425533) := rfl
  have hInt35 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3823850146389160425533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (243848915325000000000 : Int) * 3823850146389160425533 = (243848915325000000000 : Int) * 3823850146389160425533 := rfl
  have hBridge38 : ((q11EdgeS001G015082P05AtanReduced - ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P05AtanReduced * ((q11EdgeS001G015082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P05AtanDown_exact : rdn q11EdgeS001G015082P05AtanRatio = q11EdgeS001G015082P05AtanDown := by
  have hBridge1 : q11EdgeS001G015082P05AtanRatio = N3.frac (243848915325000000000) (3823850146389160425533) := rfl
  have hInt2 : 0 < (3823850146389160425533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70116429137 : Int) * 3823850146389160425533 ≤ (243848915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 600098665390640044979 rfl
  have hInt4 : (243848915325000000000 : Int) * 1099511627776 < ((70116429137 : Int)+1) * 3823850146389160425533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3223751480998520380553 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P05AtanRatio) = N3.frac (70116429137) 1099511627776 := root129_rdn_cert (70116429137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70116429137 : Int) * 1099511627776 = (70116429137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P05AtanRatio) = q11EdgeS001G015082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P05AtanUp_exact : rup q11EdgeS001G015082P05AtanRatio = q11EdgeS001G015082P05AtanUp := by
  have hBridge1 : q11EdgeS001G015082P05AtanRatio = N3.frac (243848915325000000000) (3823850146389160425533) := rfl
  have hInt2 : 0 < (3823850146389160425533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70116429138 : Int)-1) * 3823850146389160425533 < (243848915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600098665390640044978 rfl
  have hInt4 : (243848915325000000000 : Int) * 1099511627776 ≤ (70116429138 : Int) * 3823850146389160425533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3223751480998520380554 rfl
  have hBridge5 : (rup q11EdgeS001G015082P05AtanRatio) = N3.frac (70116429138) 1099511627776 := root129_rup_cert (70116429138 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P05AtanUp = N3.frac (35058214569) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70116429138 : Int) * 549755813888 = (35058214569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P05AtanRatio) = q11EdgeS001G015082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P05AtanH0 : Rat := ((8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G015082P05AtanH1 : Rat := ((2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G015082P05AtanH2 : Rat := ((1220879553913018912867998395894332834962781440611620084316975977789781535013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G015082P05AtanH3 : Rat := ((144232538510789184750891403557866282656028531098879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G015082P05AtanH4 : Rat := ((13253937193046605438685015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G015082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P05AtanP1 : Rat := ((4916313634923942564769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082P05AtanP2 : Rat := ((24170139756939068813267195384083917760023361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082P05AtanP3 : Rat := ((118827987645056811031781170255902305121399522859525527619695568609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082P05AtanP4 : Rat := ((584195655869966588451220209042983839256963131249545097265315751773178586405583265736321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082P05AtanP5 : Rat := ((2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082P05AtanP6 : Rat := ((14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082P05AtanH6_exact : hsum (-q11EdgeS001G015082P05AtanDown ^ 2) 6 0 = q11EdgeS001G015082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge8 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (-4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P05AtanH5_exact : hsum (-q11EdgeS001G015082P05AtanDown ^ 2) 5 1 = q11EdgeS001G015082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge8 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (-4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4916313634923942564769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH6)) = q11EdgeS001G015082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P05AtanDown ^ 2) 5 0 q11EdgeS001G015082P05AtanH6 q11EdgeS001G015082P05AtanH5 q11EdgeS001G015082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5dd5f879cde71a74 : q11EdgeS001G015082P05AtanH4 = N3.frac (13253937193046605438685015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanH4_exact : hsum (-q11EdgeS001G015082P05AtanDown ^ 2) 4 2 = q11EdgeS001G015082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge8 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (-4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P05AtanH4 = N3.frac (13253937193046605438685015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5dd5f879cde71a74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4916313634923942564769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4916313634923942564769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH5) = N3.frac (-4916313634923942564769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4916313634923942564769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253937193046605438685015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH5)) = N3.frac (13253937193046605438685015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253937193046605438685015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253937193046605438685015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH5)) = q11EdgeS001G015082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P05AtanDown ^ 2) 4 1 q11EdgeS001G015082P05AtanH5 q11EdgeS001G015082P05AtanH4 q11EdgeS001G015082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_954b097e9f66a439 : q11EdgeS001G015082P05AtanH3 = N3.frac (144232538510789184750891403557866282656028531098879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanH3_exact : hsum (-q11EdgeS001G015082P05AtanDown ^ 2) 3 3 = q11EdgeS001G015082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge8 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (-4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P05AtanH3 = N3.frac (144232538510789184750891403557866282656028531098879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_954b097e9f66a439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P05AtanH4 = N3.frac (13253937193046605438685015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5dd5f879cde71a74
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4916313634923942564769 : Int) * (13253937193046605438685015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65160512138600593039056411577962327129827236535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH4) = N3.frac (-65160512138600593039056411577962327129827236535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65160512138600593039056411577962327129827236535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144232538510789184750891403557866282656028531098879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH4)) = N3.frac (144232538510789184750891403557866282656028531098879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144232538510789184750891403557866282656028531098879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144232538510789184750891403557866282656028531098879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH4)) = q11EdgeS001G015082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P05AtanDown ^ 2) 3 2 q11EdgeS001G015082P05AtanH4 q11EdgeS001G015082P05AtanH3 q11EdgeS001G015082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f203717fad1d095e : q11EdgeS001G015082P05AtanH2 = N3.frac (1220879553913018912867998395894332834962781440611620084316975977789781535013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanH2_exact : hsum (-q11EdgeS001G015082P05AtanDown ^ 2) 2 4 = q11EdgeS001G015082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge8 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (-4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P05AtanH2 = N3.frac (1220879553913018912867998395894332834962781440611620084316975977789781535013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f203717fad1d095e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P05AtanH3 = N3.frac (144232538510789184750891403557866282656028531098879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_954b097e9f66a439
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4916313634923942564769 : Int) * (144232538510789184750891403557866282656028531098879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-709092395680285506645354424101939301132979984636770732259423941200793951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH3) = N3.frac (-709092395680285506645354424101939301132979984636770732259423941200793951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-709092395680285506645354424101939301132979984636770732259423941200793951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220879553913018912867998395894332834962781440611620084316975977789781535013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH3)) = N3.frac (1220879553913018912867998395894332834962781440611620084316975977789781535013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220879553913018912867998395894332834962781440611620084316975977789781535013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220879553913018912867998395894332834962781440611620084316975977789781535013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH3)) = q11EdgeS001G015082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P05AtanDown ^ 2) 2 3 q11EdgeS001G015082P05AtanH3 q11EdgeS001G015082P05AtanH2 q11EdgeS001G015082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c204e65523ae617 : q11EdgeS001G015082P05AtanH1 = N3.frac (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanH1_exact : hsum (-q11EdgeS001G015082P05AtanDown ^ 2) 1 5 = q11EdgeS001G015082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge8 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (-4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P05AtanH1 = N3.frac (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c204e65523ae617
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P05AtanH2 = N3.frac (1220879553913018912867998395894332834962781440611620084316975977789781535013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f203717fad1d095e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4916313634923942564769 : Int) * (1220879553913018912867998395894332834962781440611620084316975977789781535013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6002226797502435517749225860320300715307381998088712198252471493986442964951112598622108993756997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH2) = N3.frac (-6002226797502435517749225860320300715307381998088712198252471493986442964951112598622108993756997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6002226797502435517749225860320300715307381998088712198252471493986442964951112598622108993756997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH2)) = N3.frac (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH2)) = q11EdgeS001G015082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P05AtanDown ^ 2) 1 4 q11EdgeS001G015082P05AtanH2 q11EdgeS001G015082P05AtanH1 q11EdgeS001G015082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e48fe14bf4d2b68 : q11EdgeS001G015082P05AtanH0 = N3.frac (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanH0_exact : hsum (-q11EdgeS001G015082P05AtanDown ^ 2) 0 6 = q11EdgeS001G015082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge8 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (-4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P05AtanH0 = N3.frac (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e48fe14bf4d2b68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P05AtanH1 = N3.frac (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c204e65523ae617
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4916313634923942564769 : Int) * (2461062799691148709648500844765512391650816341323845237090580585540677340311688722677899101417988283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12099356598525686065570647690641626871057366793620724420689714314844031183544944295250463455078196198201886960907410601627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH1) = N3.frac (-12099356598525686065570647690641626871057366793620724420689714314844031183544944295250463455078196198201886960907410601627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12099356598525686065570647690641626871057366793620724420689714314844031183544944295250463455078196198201886960907410601627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH1)) = N3.frac (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P05AtanDown ^ 2)) * q11EdgeS001G015082P05AtanH1)) = q11EdgeS001G015082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P05AtanDown ^ 2) 0 5 q11EdgeS001G015082P05AtanH1 q11EdgeS001G015082P05AtanH0 q11EdgeS001G015082P05AtanH1_exact hBridge33
theorem q11EdgeS001G015082P05AtanP0_exact : (q11EdgeS001G015082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e3207114a09a79a : q11EdgeS001G015082P05AtanP1 = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanP1_exact : (q11EdgeS001G015082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P05AtanP1 = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e3207114a09a79a
  have hBridge2 : q11EdgeS001G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge10 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4916313634923942564769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05AtanP0 * (q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4916313634923942564769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4916313634923942564769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P05AtanP0 * (q11EdgeS001G015082P05AtanDown ^ 2)) = q11EdgeS001G015082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05AtanDown ^ 2) 0 q11EdgeS001G015082P05AtanP0 q11EdgeS001G015082P05AtanP1 q11EdgeS001G015082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2076a5a7993a908 : q11EdgeS001G015082P05AtanP2 = N3.frac (24170139756939068813267195384083917760023361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanP2_exact : (q11EdgeS001G015082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P05AtanP2 = N3.frac (24170139756939068813267195384083917760023361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2076a5a7993a908
  have hBridge2 : q11EdgeS001G015082P05AtanP1 = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e3207114a09a79a
  have hBridge3 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge10 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4916313634923942564769 : Int) * (4916313634923942564769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24170139756939068813267195384083917760023361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05AtanP1 * (q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (24170139756939068813267195384083917760023361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24170139756939068813267195384083917760023361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24170139756939068813267195384083917760023361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P05AtanP1 * (q11EdgeS001G015082P05AtanDown ^ 2)) = q11EdgeS001G015082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05AtanDown ^ 2) 1 q11EdgeS001G015082P05AtanP1 q11EdgeS001G015082P05AtanP2 q11EdgeS001G015082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df656397ad9dc03b : q11EdgeS001G015082P05AtanP3 = N3.frac (118827987645056811031781170255902305121399522859525527619695568609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanP3_exact : (q11EdgeS001G015082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P05AtanP3 = N3.frac (118827987645056811031781170255902305121399522859525527619695568609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df656397ad9dc03b
  have hBridge2 : q11EdgeS001G015082P05AtanP2 = N3.frac (24170139756939068813267195384083917760023361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2076a5a7993a908
  have hBridge3 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge10 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24170139756939068813267195384083917760023361 : Int) * (4916313634923942564769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (118827987645056811031781170255902305121399522859525527619695568609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05AtanP2 * (q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (118827987645056811031781170255902305121399522859525527619695568609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118827987645056811031781170255902305121399522859525527619695568609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (118827987645056811031781170255902305121399522859525527619695568609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P05AtanP2 * (q11EdgeS001G015082P05AtanDown ^ 2)) = q11EdgeS001G015082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05AtanDown ^ 2) 2 q11EdgeS001G015082P05AtanP2 q11EdgeS001G015082P05AtanP3 q11EdgeS001G015082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0823001d8fe692e : q11EdgeS001G015082P05AtanP4 = N3.frac (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanP4_exact : (q11EdgeS001G015082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P05AtanP4 = N3.frac (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0823001d8fe692e
  have hBridge2 : q11EdgeS001G015082P05AtanP3 = N3.frac (118827987645056811031781170255902305121399522859525527619695568609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df656397ad9dc03b
  have hBridge3 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge10 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118827987645056811031781170255902305121399522859525527619695568609 : Int) * (4916313634923942564769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05AtanP3 * (q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P05AtanP3 * (q11EdgeS001G015082P05AtanDown ^ 2)) = q11EdgeS001G015082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05AtanDown ^ 2) 3 q11EdgeS001G015082P05AtanP3 q11EdgeS001G015082P05AtanP4 q11EdgeS001G015082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_350895dd21606be2 : q11EdgeS001G015082P05AtanP5 = N3.frac (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanP5_exact : (q11EdgeS001G015082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P05AtanP5 = N3.frac (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_350895dd21606be2
  have hBridge2 : q11EdgeS001G015082P05AtanP4 = N3.frac (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0823001d8fe692e
  have hBridge3 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge10 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584195655869966588451220209042983839256963131249545097265315751773178586405583265736321 : Int) * (4916313634923942564769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05AtanP4 * (q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P05AtanP4 * (q11EdgeS001G015082P05AtanDown ^ 2)) = q11EdgeS001G015082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05AtanDown ^ 2) 4 q11EdgeS001G015082P05AtanP4 q11EdgeS001G015082P05AtanP5 q11EdgeS001G015082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_587bf7624c460d0c : q11EdgeS001G015082P05AtanP6 = N3.frac (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanP6_exact : (q11EdgeS001G015082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P05AtanP6 = N3.frac (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_587bf7624c460d0c
  have hBridge2 : q11EdgeS001G015082P05AtanP5 = N3.frac (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_350895dd21606be2
  have hBridge3 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70116429137 : Int) * (70116429137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4916313634923942564769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P05AtanDown ^ 2) = (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanDown) := pow_two q11EdgeS001G015082P05AtanDown
  have hBridge10 : (q11EdgeS001G015082P05AtanDown ^ 2) = N3.frac (4916313634923942564769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2872089068416852102538605897346309036371451087005166960712105814689282963622542045728764460706317304018274849 : Int) * (4916313634923942564769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P05AtanP5 * (q11EdgeS001G015082P05AtanDown ^ 2)) = N3.frac (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P05AtanP5 * (q11EdgeS001G015082P05AtanDown ^ 2)) = q11EdgeS001G015082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P05AtanDown ^ 2) 5 q11EdgeS001G015082P05AtanP5 q11EdgeS001G015082P05AtanP6 q11EdgeS001G015082P05AtanP5_exact hBridge19
def q11EdgeS001G015082P05AtanSeries : QI := ⟨((9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Rat) / (45045 * 2 ^ 520)), ((9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G015082P05AtanShifted : QI := ⟨((9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Rat) / (45045 * 2 ^ 520)), ((9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G015082P05AtanPositive : QI := ⟨((4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G015082P05AtanValue : QI := ⟨((1657087212807 : Rat) / 1099511627776), ((1657087212809 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be687173ce7525d8 : q11EdgeS001G015082P05AtanSeries.lo = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a88ab4466f03316f : q11EdgeS001G015082P05AtanSeries.hi = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanSeries_exact : atser q11EdgeS001G015082P05AtanRatio = q11EdgeS001G015082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P05AtanRatio q11EdgeS001G015082P05AtanDown q11EdgeS001G015082P05AtanUp q11EdgeS001G015082P05AtanH0 q11EdgeS001G015082P05AtanP6 q11EdgeS001G015082P05AtanSeries
    q11EdgeS001G015082P05AtanDown_exact q11EdgeS001G015082P05AtanUp_exact q11EdgeS001G015082P05AtanH0_exact q11EdgeS001G015082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P05AtanDown = N3.frac (70116429137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P05AtanUp = N3.frac (35058214569) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082P05AtanH0 = N3.frac (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e48fe14bf4d2b68
  have hBridge7 : q11EdgeS001G015082P05AtanP6 = N3.frac (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_587bf7624c460d0c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70116429137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70116429137 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (70116429137 : Int) * (8935396470972612577092189283299794517681373205359638747537544956098499979104809795096470685660599389727202603924662653946213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (626518093467951067229439439398680859825667097898449658841635704161232249776898376693745176909919219142752847139325487062049997224008181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanH0) = N3.frac (626518093467951067229439439398680859825667097898449658841635704161232249776898376693745176909919219142752847139325487062049997224008181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70116429137 : Int) * (14120090647773774127190188430517333243722224369468341980093055094443003012792363825381565009099299749217659556453361639631826194881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (990050335312646260396174872010045844633663695113841506812076962195349663231933282657088744946669811062341897479052982450679072163273988647697 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanP6) = N3.frac (990050335312646260396174872010045844633663695113841506812076962195349663231933282657088744946669811062341897479052982450679072163273988647697) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (990050335312646260396174872010045844633663695113841506812076962195349663231933282657088744946669811062341897479052982450679072163273988647697 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (990050335312646260396174872010045844633663695113841506812076962195349663231933282657088744946669811062341897479052982450679072163273988647697 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanP6) / (13 : Rat)) = N3.frac (990050335312646260396174872010045844633663695113841506812076962195349663231933282657088744946669811062341897479052982450679072163273988647697) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((626518093467951067229439439398680859825667097898449658841635704161232249776898376693745176909919219142752847139325487062049997224008181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (990050335312646260396174872010045844633663695113841506812076962195349663231933282657088744946669811062341897479052982450679072163273988647697 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanH0) - ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanP6) / (13 : Rat))) = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((626518093467951067229439439398680859825667097898449658841635704161232249776898376693745176909919219142752847139325487062049997224008181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (990050335312646260396174872010045844633663695113841506812076962195349663231933282657088744946669811062341897479052982450679072163273988647697 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9846380695438792138600992429990801282184587519509736574266009020706068544002223873917804324879125845189636077096942366487168603137573100414933734004508702206233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanH0) + ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanP6) / (13 : Rat))) = N3.frac (9846380695438792138600992429990801282184587519509736574266009020706068544002223873917804324879125845189636077096942366487168603137573100414933734004508702206233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35058214569 : Int) * 1099511627776 - (70116429137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082P05AtanUp - q11EdgeS001G015082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9846380695438792138600992429990801282184587519509736574266009020706068544002223873917804324879125845189636077096942366487168603137573100414933734004508702206233 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanH0) + ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P05AtanUp - q11EdgeS001G015082P05AtanDown)) = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P05AtanSeries.lo = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be687173ce7525d8
  have hBridge52 : q11EdgeS001G015082P05AtanSeries.hi = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a88ab4466f03316f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanH0) - ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanP6) / (13 : Rat))) = q11EdgeS001G015082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanH0) + ((q11EdgeS001G015082P05AtanDown * q11EdgeS001G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P05AtanUp - q11EdgeS001G015082P05AtanDown)) = q11EdgeS001G015082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bdc37e348711a3e7 : q11EdgeS001G015082P05AtanShifted.lo = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc67ccfb338652ef : q11EdgeS001G015082P05AtanShifted.hi = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanShifted_exact : atanS q11EdgeS001G015082P05AtanReduced = q11EdgeS001G015082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P05AtanReduced q11EdgeS001G015082P05AtanRatio q11EdgeS001G015082P05AtanIndex q11EdgeS001G015082P05AtanSeries q11EdgeS001G015082P05AtanShifted
    q11EdgeS001G015082P05AtanIndex_exact q11EdgeS001G015082P05AtanRatio_exact q11EdgeS001G015082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P05AtanSeries.lo = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be687173ce7525d8
  have hBridge5 : q11EdgeS001G015082P05AtanSeries.hi = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a88ab4466f03316f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P05AtanSeries.lo) = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P05AtanSeries.hi) = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P05AtanShifted.lo = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdc37e348711a3e7
  have hBridge17 : q11EdgeS001G015082P05AtanShifted.hi = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc67ccfb338652ef
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P05AtanSeries.lo) = q11EdgeS001G015082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P05AtanSeries.hi) = q11EdgeS001G015082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_906734245e929ad2 : q11EdgeS001G015082P05AtanPositive.lo = N3.frac (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ec221e21cc69d94 : q11EdgeS001G015082P05AtanPositive.hi = N3.frac (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P05AtanPositive_exact : atanP q11EdgeS001G015082P05AtanMagnitude = q11EdgeS001G015082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P05AtanMagnitude q11EdgeS001G015082P05AtanReduced q11EdgeS001G015082P05AtanShifted q11EdgeS001G015082P05AtanPositive
    q11EdgeS001G015082P05AtanReduced_exact q11EdgeS001G015082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P05AtanMagnitude = N3.frac (3823850146389160425533) (243848915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt7 : (1 : Int) * 243848915325000000000 < (3823850146389160425533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3580001231064160425532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P05AtanShifted.lo = N3.frac (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdc37e348711a3e7
  have hBridge24 : q11EdgeS001G015082P05AtanShifted.hi = N3.frac (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc67ccfb338652ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9846380695579411302049976300053385329400620695752182177602352646196519269248548743892940667237445033602131072937836770599532364465898554479407274816130543184153 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P05AtanShifted.hi) = N3.frac (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9846380695438785277552168713352216736692724489892033262976601881784426336308875860144638127581477031564633596675151704457819073300404717208963642515767373666023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P05AtanShifted.lo) = N3.frac (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P05AtanPositive.lo = N3.frac (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_906734245e929ad2
  have hBridge46 : q11EdgeS001G015082P05AtanPositive.hi = N3.frac (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec221e21cc69d94
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P05AtanShifted.hi) = q11EdgeS001G015082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P05AtanShifted.lo) = q11EdgeS001G015082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P05AtanValue_exact : atanI q11EdgeS001G015082P05AtanArgument = q11EdgeS001G015082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P05AtanArgument q11EdgeS001G015082P05AtanMagnitude q11EdgeS001G015082P05AtanPositive q11EdgeS001G015082P05AtanValue
    q11EdgeS001G015082P05AtanMagnitude_exact q11EdgeS001G015082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P05AtanArgument = N3.frac (3823850146389160425533) (243848915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (243848915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243848915324999999999 rfl
  have hInt7 : (0 : Int) * 243848915325000000000 ≤ (3823850146389160425533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823850146389160425533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P05AtanPositive.lo = N3.frac (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_906734245e929ad2
  have hBridge10 : q11EdgeS001G015082P05AtanPositive.hi = N3.frac (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec221e21cc69d94
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1657087212807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2388207506832370158784036143505701188759663739668719383188140966960011854051499451372055356769094472353493749914382631792225884365842260609599857940662728640112748749737951232 rfl
  have hInt13 : (4444469788113451556899707397828531173597941374345067139549923701544459205272965020312581543634722247335868936959026552060002760578787648434764579262663858290058811796770999307 : Int) * 1099511627776 < ((1657087212807 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 560790091821264051910846454366282887472309079611477685657356226557795083129471855122282669407312582823740063816136236179977942056345889992143812564606109759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P05AtanPositive.lo) = N3.frac (1657087212807) 1099511627776 := root129_rdn_cert (1657087212807 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1657087212809 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2388351409667283458760307196075273117945125313063587520738925737487096373319747727031417094163801507012666147301581877321955273803501461225147662607558633145878453218101428223 rfl
  have hInt17 : (4444469788116133785470089890145780984374390492188632170759974380696938012977034289493753619314431425196265307346994102666045509450248886826567348583609240600343874448613749749 : Int) * 1099511627776 ≤ (1657087212809 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 560646188986350751934575401796710958286847506216609548106571456030710563861223579462920932012605548164567666428936990650248552618686689376596007897710205254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G015082P05AtanPositive.hi) = N3.frac (1657087212809) 1099511627776 := root129_rup_cert (1657087212809 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P05AtanValue.lo = N3.frac (1657087212807) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082P05AtanValue.hi = N3.frac (1657087212809) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657087212807 : Int) * 1099511627776 = (1657087212807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P05AtanPositive.lo) = q11EdgeS001G015082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657087212809 : Int) * 1099511627776 = (1657087212809 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P05AtanPositive.hi) = q11EdgeS001G015082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P05 : EV := ⟨⟨((-803606125193 : Rat) / 1099511627776), ((-803606125191 : Rat) / 1099511627776)⟩, ⟨((58436804403 : Rat) / 137438953472), ((467494435225 : Rat) / 1099511627776)⟩, ⟨((1657087212807 : Rat) / 1099511627776), ((1657087212809 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082P05AtU_exact : edge q11EdgeS001G015082P05U q11EdgeS001G015082Y = q11EdgeS001G015082P05 := by
  refine q11Edge082_exact q11EdgeS001G015082P05U q11EdgeS001G015082Y q11EdgeS001G015082P05LogArgument q11EdgeS001G015082P05AtanArgument q11EdgeS001G015082P05LogValue q11EdgeS001G015082P05AtanValue q11EdgeS001G015082P05
    q11EdgeS001G015082P05LogArgument_exact q11EdgeS001G015082P05AtanArgument_exact q11EdgeS001G015082P05LogValue_exact q11EdgeS001G015082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P05U = N3.frac (3823850146389160425533) (2504535557560319522500) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (2504535557560319522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504535557560319522499 rfl
  have hInt18 : (0 : Int) * 2504535557560319522500 ≤ (3823850146389160425533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823850146389160425533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P05LogValue.lo = N3.frac (58436804403) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G015082P05LogValue.hi = N3.frac (467494435225) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (58436804403 : Int) * (137438953472 : Int) = (58436804403 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.lo) = N3.frac (58436804403) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467494435225 : Int) * (1099511627776 : Int) = (467494435225 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.hi) = N3.frac (467494435225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P05AtanValue.lo = N3.frac (1657087212807) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082P05AtanValue.hi = N3.frac (1657087212809) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((58436804403 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79002149069 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.lo) - (1 : Rat)) = N3.frac (-79002149069) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3823850146389160425533 : Int) * (-79002149069 : Int) * (344220745964502332686330757120000 : Int) = (-302092379282553924023713539778777 : Int) * 2504535557560319522500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302092379282553924023713539778777) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1657087212807 : Int) * (8605518649112558317158268928 : Int) = (1262746623255982495522734375 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.lo) = N3.frac (1262746623255982495522734375) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302092379282553924023713539778777 : Int) * 8605518649112558317158268928 + (1262746623255982495522734375 : Int) * 344220745964502332686330757120000) * (344220745964502332686330757120000 : Int) = (-251582514352314624202804164778777 : Int) * 344220745964502332686330757120000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.lo)) = N3.frac (-251582514352314624202804164778777) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467494435225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632017192551 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.hi) - (1 : Rat)) = N3.frac (-632017192551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2504535557560319522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3823850146389160425533 : Int) * (-632017192551 : Int) * (2753765967716018661490646056960000 : Int) = (-2416739034256607542043319157804683 : Int) * 2504535557560319522500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2416739034256607542043319157804683) (2753765967716018661490646056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (117883817111130935851483136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1657087212809 : Int) * (117883817111130935851483136 : Int) = (17297898948732966455390625 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.hi) = N3.frac (17297898948732966455390625) (117883817111130935851483136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (117883817111130935851483136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2416739034256607542043319157804683 : Int) * 117883817111130935851483136 + (17297898948732966455390625 : Int) * 2753765967716018661490646056960000) * (2753765967716018661490646056960000 : Int) = (-2012660114814205445645394157804683 : Int) * 2753765967716018661490646056960000 * 117883817111130935851483136 := rfl
  have hBridge77 : ((q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.hi)) = N3.frac (-2012660114814205445645394157804683) (2753765967716018661490646056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344220745964502332686330757120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-803606125193 : Int) * 344220745964502332686330757120000 ≤ (-251582514352314624202804164778777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85376284157116846315969915650048 rfl
  have hInt80 : (-251582514352314624202804164778777 : Int) * 1099511627776 < ((-803606125193 : Int)+1) * 344220745964502332686330757120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258844461807385486370360841469951 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.lo))) = N3.frac (-803606125193) 1099511627776 := root129_rdn_cert (-803606125193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2753765967716018661490646056960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-803606125191 : Int)-1) * 2753765967716018661490646056960000 < (-2012660114814205445645394157804683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2669841440009563261411302930644991 rfl
  have hInt84 : (-2012660114814205445645394157804683 : Int) * 1099511627776 ≤ (-803606125191 : Int) * 2753765967716018661490646056960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83924527706455400079343126315008 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.hi))) = N3.frac (-803606125191) 1099511627776 := root129_rup_cert (-803606125191 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P05.g.lo = N3.frac (-803606125193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-803606125193 : Int) * 1099511627776 = (-803606125193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.lo))) = q11EdgeS001G015082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P05.g.hi = N3.frac (-803606125191) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-803606125191 : Int) * 1099511627776 = (-803606125191 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P05AtanValue.hi))) = q11EdgeS001G015082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P05.l.lo = N3.frac (58436804403) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (58436804403 : Int) * 137438953472 = (58436804403 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.lo) = q11EdgeS001G015082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P05.l.hi = N3.frac (467494435225) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467494435225 : Int) * 1099511627776 = (467494435225 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P05LogValue.hi) = q11EdgeS001G015082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P05.a.lo = N3.frac (1657087212807) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657087212807 : Int) * 1099511627776 = (1657087212807 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082P05AtanValue.lo = q11EdgeS001G015082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P05.a.hi = N3.frac (1657087212809) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657087212809 : Int) * 1099511627776 = (1657087212809 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082P05AtanValue.hi = q11EdgeS001G015082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P05_exact : edge (q11EdgeS001G015082X - pinnedEdge 5) q11EdgeS001G015082Y = q11EdgeS001G015082P05 := by
  rw [q11EdgeS001G015082P05U_exact]
  exact q11EdgeS001G015082P05AtU_exact

end Li2Lean.P0.Q11Data
end
