/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082P04U : Rat := ((13198272705001537619 : Rat) / 8058795039989405000)
def q11EdgeS002G031082P04LogArgument : Rat := ((176661018949256114938756781154272189161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082P04AtanArgument : Rat := ((13198272705001537619 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082P04U_exact : q11EdgeS002G031082X - pinnedEdge 4 = q11EdgeS002G031082P04U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (24 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (13198272705001537619 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 4) = N3.frac (13198272705001537619) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P04U = N3.frac (13198272705001537619) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13198272705001537619 : Int) * 8058795039989405000 = (13198272705001537619 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 4) = q11EdgeS002G031082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P04LogArgument_exact : q11EdgeS002G031082P04U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P04LogArgument := by
  have hBridge1 : q11EdgeS002G031082P04U = N3.frac (13198272705001537619) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13198272705001537619 : Int) * (13198272705001537619 : Int) * (64944177496557835733102512254025000000 : Int) = (174194402395588604854756781154272189161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082P04U * q11EdgeS002G031082P04U) = N3.frac (174194402395588604854756781154272189161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04U ^ 2) = (q11EdgeS002G031082P04U * q11EdgeS002G031082P04U) := pow_two q11EdgeS002G031082P04U
  have hBridge8 : (q11EdgeS002G031082P04U ^ 2) = N3.frac (174194402395588604854756781154272189161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((174194402395588604854756781154272189161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (176661018949256114938756781154272189161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P04U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (176661018949256114938756781154272189161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P04LogArgument = N3.frac (176661018949256114938756781154272189161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176661018949256114938756781154272189161 : Int) * 64944177496557835733102512254025000000 = (176661018949256114938756781154272189161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082P04U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P04AtanArgument_exact : q11EdgeS002G031082P04U / q11EdgeS002G031082Y = q11EdgeS002G031082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P04U = N3.frac (13198272705001537619) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13198272705001537619 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (13198272705001537619 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P04U / q11EdgeS002G031082Y) = N3.frac (13198272705001537619) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P04AtanArgument = N3.frac (13198272705001537619) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13198272705001537619 : Int) * 1570546578000000000 = (13198272705001537619 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P04U / q11EdgeS002G031082Y) = q11EdgeS002G031082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P04LogK : Int := 2
def q11EdgeS002G031082P04LogDown : Rat := ((373861160455 : Rat) / 549755813888)
def q11EdgeS002G031082P04LogUp : Rat := ((747722320911 : Rat) / 1099511627776)
def q11EdgeS002G031082P04LogY : Rat := ((-175894653433 : Rat) / 923616974343)
theorem q11EdgeS002G031082P04LogK_exact : logRed q11EdgeS002G031082P04LogArgument = q11EdgeS002G031082P04LogK := by
  have hBridge1 : q11EdgeS002G031082P04LogArgument = N3.frac (176661018949256114938756781154272189161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2042529110254466574839541103395219559 : Int) * 176661018949256114938756781154272189161 + (5556083512955360842621962083116664447 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P04LogArgument.num = (176661018949256114938756781154272189161 : Int) ∧ q11EdgeS002G031082P04LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-2042529110254466574839541103395219559) (5556083512955360842621962083116664447) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 176661018949256114938756781154272189161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (176661018949256114938756781154272189161 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 176661018949256114938756781154272189161 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176661018949256114938756781154272189161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (176661018949256114938756781154272189161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P04LogArgument / pow2z (2 : Int)) = N3.frac (176661018949256114938756781154272189161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259776709986231342932410049016100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259776709986231342932410049016099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (176661018949256114938756781154272189161 : Int) * 3 ≤ (4 : Int) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 509123783097157026913369852601583432517 rfl
  have hBridge42 : (q11EdgeS002G031082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (259776709986231342932410049016100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259776709986231342932410049016099999999 rfl
  have hInt45 : (2 : Int) * 259776709986231342932410049016100000000 ≤ (176661018949256114938756781154272189161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10429636875305658951450245430616567483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 176661018949256114938756781154272189161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G031082P04LogDown_exact : rdn (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK) = q11EdgeS002G031082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogArgument = N3.frac (176661018949256114938756781154272189161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176661018949256114938756781154272189161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (176661018949256114938756781154272189161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK) = N3.frac (176661018949256114938756781154272189161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259776709986231342932410049016100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747722320910 : Int) * 259776709986231342932410049016100000000 ≤ (176661018949256114938756781154272189161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194498199026451886566860924327093735936 rfl
  have hInt18 : (176661018949256114938756781154272189161 : Int) * 1099511627776 < ((747722320910 : Int)+1) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65278510959779456365549124689006264063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK)) = N3.frac (747722320910) 1099511627776 := root129_rdn_cert (747722320910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P04LogDown = N3.frac (373861160455) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747722320910 : Int) * 549755813888 = (373861160455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK)) = q11EdgeS002G031082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P04LogUp_exact : rup (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK) = q11EdgeS002G031082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogArgument = N3.frac (176661018949256114938756781154272189161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176661018949256114938756781154272189161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (176661018949256114938756781154272189161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK) = N3.frac (176661018949256114938756781154272189161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259776709986231342932410049016100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747722320911 : Int)-1) * 259776709986231342932410049016100000000 < (176661018949256114938756781154272189161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194498199026451886566860924327093735935 rfl
  have hInt18 : (176661018949256114938756781154272189161 : Int) * 1099511627776 ≤ (747722320911 : Int) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65278510959779456365549124689006264064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK)) = N3.frac (747722320911) 1099511627776 := root129_rup_cert (747722320911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P04LogUp = N3.frac (747722320911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747722320911 : Int) * 1099511627776 = (747722320911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P04LogArgument / pow2z q11EdgeS002G031082P04LogK)) = q11EdgeS002G031082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P04LogY_exact : logCoordinate q11EdgeS002G031082P04LogDown = q11EdgeS002G031082P04LogY := by
  have hBridge1 : q11EdgeS002G031082P04LogDown = N3.frac (373861160455) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((373861160455 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175894653433 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P04LogDown - (1 : Rat)) = N3.frac (-175894653433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((373861160455 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923616974343 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P04LogDown + (1 : Rat)) = N3.frac (923616974343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175894653433 : Int) * 549755813888 * (923616974343 : Int) = (-175894653433 : Int) * 549755813888 * (923616974343 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P04LogDown - (1 : Rat)) / (q11EdgeS002G031082P04LogDown + (1 : Rat))) = N3.frac (-175894653433) (923616974343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P04LogDown = ((q11EdgeS002G031082P04LogDown - (1 : Rat)) / (q11EdgeS002G031082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P04LogDown = N3.frac (-175894653433) (923616974343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt23 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175894653433 : Int) * 923616974343 = (-175894653433 : Int) * 923616974343 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P04LogDown = q11EdgeS002G031082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P04LogH0 : Rat := ((8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588 : Rat) / 8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565)
def q11EdgeS002G031082P04LogH1 : Rat := ((3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407 : Rat) / 9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685)
def q11EdgeS002G031082P04LogH2 : Rat := ((2336945966313990657216885738158871090211529601926076967593521414300125408 : Rat) / 11381326172562609002041678928535927541872241776851341264103311784834711565)
def q11EdgeS002G031082P04LogH3 : Rat := ((392261358452014772278361321848617082137639962171 : Rat) / 2668327018717899135925834297256291769724782583737)
def q11EdgeS002G031082P04LogH4 : Rat := ((357859327044316064121020 : Rat) / 3127917156079899041032713)
def q11EdgeS002G031082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P04LogP1 : Rat := ((30938929106315178685489 : Rat) / 853068315294517920281649)
def q11EdgeS002G031082P04LogP2 : Rat := ((957217334245596541248232221489454573979169121 : Rat) / 727725550559427037070682081069897755379486159201)
def q11EdgeS002G031082P04LogP3 : Rat := ((29615279243560511883492673309844387589763006345705668853625199585169 : Rat) / 620799609412505945565909759738323320465758642373709523496544279172802449)
def q11EdgeS002G031082P04LogP4 : Rat := ((916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641 : Rat) / 529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401)
def q11EdgeS002G031082P04LogP5 : Rat := ((28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449 : Rat) / 451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249)
def q11EdgeS002G031082P04LogP6 : Rat := ((877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561 : Rat) / 385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601)
theorem q11EdgeS002G031082P04LogH6_exact : hsum (q11EdgeS002G031082P04LogY ^ 2) 6 0 = q11EdgeS002G031082P04LogH6 := by
  have hBridge1 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt2 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge6 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge8 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P04LogH5_exact : hsum (q11EdgeS002G031082P04LogY ^ 2) 5 1 = q11EdgeS002G031082P04LogH5 := by
  have hBridge1 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt2 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge6 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge8 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30938929106315178685489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 853068315294517920281649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH6)) = q11EdgeS002G031082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 5 0 q11EdgeS002G031082P04LogH6 q11EdgeS002G031082P04LogH5 q11EdgeS002G031082P04LogH6_exact hBridge32
theorem q11EdgeS002G031082P04LogH4_exact : hsum (q11EdgeS002G031082P04LogY ^ 2) 4 2 = q11EdgeS002G031082P04LogH4 := by
  have hBridge1 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt2 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge6 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge8 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogH4 = N3.frac (357859327044316064121020) (3127917156079899041032713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9383751468239697123098139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30938929106315178685489 : Int) * (1 : Int) * (9383751468239697123098139 : Int) = (30938929106315178685489 : Int) * 853068315294517920281649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH5) = N3.frac (30938929106315178685489) (9383751468239697123098139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9383751468239697123098139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3127917156079899041032713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9383751468239697123098139 + (30938929106315178685489 : Int) * 9) * (3127917156079899041032713 : Int) = (357859327044316064121020 : Int) * 9 * 9383751468239697123098139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH5)) = N3.frac (357859327044316064121020) (3127917156079899041032713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3127917156079899041032713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3127917156079899041032713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (357859327044316064121020 : Int) * 3127917156079899041032713 = (357859327044316064121020 : Int) * 3127917156079899041032713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH5)) = q11EdgeS002G031082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 4 1 q11EdgeS002G031082P04LogH5 q11EdgeS002G031082P04LogH4 q11EdgeS002G031082P04LogH5_exact hBridge32
theorem q11EdgeS002G031082P04LogH3_exact : hsum (q11EdgeS002G031082P04LogY ^ 2) 3 3 = q11EdgeS002G031082P04LogH3 := by
  have hBridge1 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt2 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge6 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge8 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogH3 = N3.frac (392261358452014772278361321848617082137639962171) (2668327018717899135925834297256291769724782583737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P04LogH4 = N3.frac (357859327044316064121020) (3127917156079899041032713) := rfl
  have hInt19 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3127917156079899041032713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2668327018717899135925834297256291769724782583737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30938929106315178685489 : Int) * (357859327044316064121020 : Int) * (2668327018717899135925834297256291769724782583737 : Int) = (11071784349457752860384993669146829319813878780 : Int) * 853068315294517920281649 * 3127917156079899041032713 := rfl
  have hBridge23 : ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH4) = N3.frac (11071784349457752860384993669146829319813878780) (2668327018717899135925834297256291769724782583737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2668327018717899135925834297256291769724782583737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2668327018717899135925834297256291769724782583737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2668327018717899135925834297256291769724782583737 + (11071784349457752860384993669146829319813878780 : Int) * 7) * (2668327018717899135925834297256291769724782583737 : Int) = (392261358452014772278361321848617082137639962171 : Int) * 7 * 2668327018717899135925834297256291769724782583737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH4)) = N3.frac (392261358452014772278361321848617082137639962171) (2668327018717899135925834297256291769724782583737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2668327018717899135925834297256291769724782583737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668327018717899135925834297256291769724782583737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392261358452014772278361321848617082137639962171 : Int) * 2668327018717899135925834297256291769724782583737 = (392261358452014772278361321848617082137639962171 : Int) * 2668327018717899135925834297256291769724782583737 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH4)) = q11EdgeS002G031082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 3 2 q11EdgeS002G031082P04LogH4 q11EdgeS002G031082P04LogH3 q11EdgeS002G031082P04LogH4_exact hBridge32
theorem q11EdgeS002G031082P04LogH2_exact : hsum (q11EdgeS002G031082P04LogY ^ 2) 2 4 = q11EdgeS002G031082P04LogH2 := by
  have hBridge1 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt2 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge6 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge8 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogH2 = N3.frac (2336945966313990657216885738158871090211529601926076967593521414300125408) (11381326172562609002041678928535927541872241776851341264103311784834711565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P04LogH3 = N3.frac (392261358452014772278361321848617082137639962171) (2668327018717899135925834297256291769724782583737) := rfl
  have hInt19 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2668327018717899135925834297256291769724782583737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2276265234512521800408335785707185508374448355370268252820662356966942313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30938929106315178685489 : Int) * (392261358452014772278361321848617082137639962171 : Int) * (2276265234512521800408335785707185508374448355370268252820662356966942313 : Int) = (12136146360293771361709990490337116367416249311161742954571811466636619 : Int) * 853068315294517920281649 * 2668327018717899135925834297256291769724782583737 := rfl
  have hBridge23 : ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH3) = N3.frac (12136146360293771361709990490337116367416249311161742954571811466636619) (2276265234512521800408335785707185508374448355370268252820662356966942313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2276265234512521800408335785707185508374448355370268252820662356966942313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11381326172562609002041678928535927541872241776851341264103311784834711565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2276265234512521800408335785707185508374448355370268252820662356966942313 + (12136146360293771361709990490337116367416249311161742954571811466636619 : Int) * 5) * (11381326172562609002041678928535927541872241776851341264103311784834711565 : Int) = (2336945966313990657216885738158871090211529601926076967593521414300125408 : Int) * 5 * 2276265234512521800408335785707185508374448355370268252820662356966942313 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH3)) = N3.frac (2336945966313990657216885738158871090211529601926076967593521414300125408) (11381326172562609002041678928535927541872241776851341264103311784834711565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11381326172562609002041678928535927541872241776851341264103311784834711565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11381326172562609002041678928535927541872241776851341264103311784834711565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2336945966313990657216885738158871090211529601926076967593521414300125408 : Int) * 11381326172562609002041678928535927541872241776851341264103311784834711565 = (2336945966313990657216885738158871090211529601926076967593521414300125408 : Int) * 11381326172562609002041678928535927541872241776851341264103311784834711565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH3)) = q11EdgeS002G031082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 2 3 q11EdgeS002G031082P04LogH3 q11EdgeS002G031082P04LogH2 q11EdgeS002G031082P04LogH3_exact hBridge32
theorem q11EdgeS002G031082P04LogH1_exact : hsum (q11EdgeS002G031082P04LogY ^ 2) 1 5 = q11EdgeS002G031082P04LogH1 := by
  have hBridge1 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt2 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge6 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge8 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogH1 = N3.frac (3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407) (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P04LogH2 = N3.frac (2336945966313990657216885738158871090211529601926076967593521414300125408) (11381326172562609002041678928535927541872241776851341264103311784834711565) := rfl
  have hInt19 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11381326172562609002041678928535927541872241776851341264103311784834711565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30938929106315178685489 : Int) * (2336945966313990657216885738158871090211529601926076967593521414300125408 : Int) * (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) = (72302605577077776637301239568971236863174669335068370587962490843121199936053010941021289804512 : Int) * 853068315294517920281649 * 11381326172562609002041678928535927541872241776851341264103311784834711565 := rfl
  have hBridge23 : ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH2) = N3.frac (72302605577077776637301239568971236863174669335068370587962490843121199936053010941021289804512) (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 + (72302605577077776637301239568971236863174669335068370587962490843121199936053010941021289804512 : Int) * 3) * (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) = (3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407 : Int) * 3 * 9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH2)) = N3.frac (3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407) (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407 : Int) * 9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 = (3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407 : Int) * 9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH2)) = q11EdgeS002G031082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 1 4 q11EdgeS002G031082P04LogH2 q11EdgeS002G031082P04LogH1 q11EdgeS002G031082P04LogH2_exact hBridge32
theorem q11EdgeS002G031082P04LogH0_exact : hsum (q11EdgeS002G031082P04LogY ^ 2) 0 6 = q11EdgeS002G031082P04LogH0 := by
  have hBridge1 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt2 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge6 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge8 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P04LogH0 = N3.frac (8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588) (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P04LogH1 = N3.frac (3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407) (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685) := rfl
  have hInt19 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30938929106315178685489 : Int) * (3308652186858873979225890043424913376617612033100841939839535281753411671916054154211240115661407 : Int) * (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) = (102366155446681383517252413914001779111046094088635505475205811217332324640739408198193920973071547826494848580068223023 : Int) * 853068315294517920281649 * 9709048743845388607765766411567826419263312091297320707754718372730871415940003429810656477570685 := rfl
  have hBridge23 : ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH1) = N3.frac (102366155446681383517252413914001779111046094088635505475205811217332324640739408198193920973071547826494848580068223023) (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 + (102366155446681383517252413914001779111046094088635505475205811217332324640739408198193920973071547826494848580068223023 : Int) * 1) * (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) = (8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588 : Int) * 1 * 8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH1)) = N3.frac (8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588) (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588 : Int) * 8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 = (8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588 : Int) * 8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P04LogY ^ 2) * q11EdgeS002G031082P04LogH1)) = q11EdgeS002G031082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 0 5 q11EdgeS002G031082P04LogH1 q11EdgeS002G031082P04LogH0 q11EdgeS002G031082P04LogH1_exact hBridge32
theorem q11EdgeS002G031082P04LogP0_exact : (q11EdgeS002G031082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P04LogP0 := by
  have hBridge1 : q11EdgeS002G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P04LogP1_exact : (q11EdgeS002G031082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P04LogP1 := by
  have hBridge1 : q11EdgeS002G031082P04LogP1 = N3.frac (30938929106315178685489) (853068315294517920281649) := rfl
  have hBridge2 : q11EdgeS002G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt4 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge8 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge10 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30938929106315178685489 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 1 * 853068315294517920281649 := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogP0 * (q11EdgeS002G031082P04LogY ^ 2)) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30938929106315178685489 : Int) * 853068315294517920281649 = (30938929106315178685489 : Int) * 853068315294517920281649 := rfl
  have hBridge19 : (q11EdgeS002G031082P04LogP0 * (q11EdgeS002G031082P04LogY ^ 2)) = q11EdgeS002G031082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 0 q11EdgeS002G031082P04LogP0 q11EdgeS002G031082P04LogP1 q11EdgeS002G031082P04LogP0_exact hBridge19
theorem q11EdgeS002G031082P04LogP2_exact : (q11EdgeS002G031082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P04LogP2 := by
  have hBridge1 : q11EdgeS002G031082P04LogP2 = N3.frac (957217334245596541248232221489454573979169121) (727725550559427037070682081069897755379486159201) := rfl
  have hBridge2 : q11EdgeS002G031082P04LogP1 = N3.frac (30938929106315178685489) (853068315294517920281649) := rfl
  have hBridge3 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt4 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge8 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge10 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge9.trans hBridge8
  have hInt11 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (727725550559427037070682081069897755379486159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30938929106315178685489 : Int) * (30938929106315178685489 : Int) * (727725550559427037070682081069897755379486159201 : Int) = (957217334245596541248232221489454573979169121 : Int) * 853068315294517920281649 * 853068315294517920281649 := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogP1 * (q11EdgeS002G031082P04LogY ^ 2)) = N3.frac (957217334245596541248232221489454573979169121) (727725550559427037070682081069897755379486159201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (727725550559427037070682081069897755379486159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (727725550559427037070682081069897755379486159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (957217334245596541248232221489454573979169121 : Int) * 727725550559427037070682081069897755379486159201 = (957217334245596541248232221489454573979169121 : Int) * 727725550559427037070682081069897755379486159201 := rfl
  have hBridge19 : (q11EdgeS002G031082P04LogP1 * (q11EdgeS002G031082P04LogY ^ 2)) = q11EdgeS002G031082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 1 q11EdgeS002G031082P04LogP1 q11EdgeS002G031082P04LogP2 q11EdgeS002G031082P04LogP1_exact hBridge19
theorem q11EdgeS002G031082P04LogP3_exact : (q11EdgeS002G031082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P04LogP3 := by
  have hBridge1 : q11EdgeS002G031082P04LogP3 = N3.frac (29615279243560511883492673309844387589763006345705668853625199585169) (620799609412505945565909759738323320465758642373709523496544279172802449) := rfl
  have hBridge2 : q11EdgeS002G031082P04LogP2 = N3.frac (957217334245596541248232221489454573979169121) (727725550559427037070682081069897755379486159201) := rfl
  have hBridge3 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt4 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge8 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge10 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge9.trans hBridge8
  have hInt11 : (727725550559427037070682081069897755379486159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620799609412505945565909759738323320465758642373709523496544279172802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957217334245596541248232221489454573979169121 : Int) * (30938929106315178685489 : Int) * (620799609412505945565909759738323320465758642373709523496544279172802449 : Int) = (29615279243560511883492673309844387589763006345705668853625199585169 : Int) * 727725550559427037070682081069897755379486159201 * 853068315294517920281649 := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogP2 * (q11EdgeS002G031082P04LogY ^ 2)) = N3.frac (29615279243560511883492673309844387589763006345705668853625199585169) (620799609412505945565909759738323320465758642373709523496544279172802449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620799609412505945565909759738323320465758642373709523496544279172802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620799609412505945565909759738323320465758642373709523496544279172802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29615279243560511883492673309844387589763006345705668853625199585169 : Int) * 620799609412505945565909759738323320465758642373709523496544279172802449 = (29615279243560511883492673309844387589763006345705668853625199585169 : Int) * 620799609412505945565909759738323320465758642373709523496544279172802449 := rfl
  have hBridge19 : (q11EdgeS002G031082P04LogP2 * (q11EdgeS002G031082P04LogY ^ 2)) = q11EdgeS002G031082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 2 q11EdgeS002G031082P04LogP2 q11EdgeS002G031082P04LogP3 q11EdgeS002G031082P04LogP2_exact hBridge19
theorem q11EdgeS002G031082P04LogP4_exact : (q11EdgeS002G031082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P04LogP4 := by
  have hBridge1 : q11EdgeS002G031082P04LogP4 = N3.frac (916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641) (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401) := rfl
  have hBridge2 : q11EdgeS002G031082P04LogP3 = N3.frac (29615279243560511883492673309844387589763006345705668853625199585169) (620799609412505945565909759738323320465758642373709523496544279172802449) := rfl
  have hBridge3 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt4 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge8 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge10 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge9.trans hBridge8
  have hInt11 : (620799609412505945565909759738323320465758642373709523496544279172802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29615279243560511883492673309844387589763006345705668853625199585169 : Int) * (30938929106315178685489 : Int) * (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 : Int) = (916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641 : Int) * 620799609412505945565909759738323320465758642373709523496544279172802449 * 853068315294517920281649 := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogP3 * (q11EdgeS002G031082P04LogY ^ 2)) = N3.frac (916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641) (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641 : Int) * 529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 = (916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641 : Int) * 529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 := rfl
  have hBridge19 : (q11EdgeS002G031082P04LogP3 * (q11EdgeS002G031082P04LogY ^ 2)) = q11EdgeS002G031082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 3 q11EdgeS002G031082P04LogP3 q11EdgeS002G031082P04LogP4 q11EdgeS002G031082P04LogP3_exact hBridge19
theorem q11EdgeS002G031082P04LogP5_exact : (q11EdgeS002G031082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P04LogP5 := by
  have hBridge1 : q11EdgeS002G031082P04LogP5 = N3.frac (28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449) (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249) := rfl
  have hBridge2 : q11EdgeS002G031082P04LogP4 = N3.frac (916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641) (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401) := rfl
  have hBridge3 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt4 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge8 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge10 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge9.trans hBridge8
  have hInt11 : (529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916265024980246088966825419607161063823623133554901545537702619270025419986452833519912641 : Int) * (30938929106315178685489 : Int) * (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 : Int) = (28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449 : Int) * 529584476937021196787223622449154168323453386798035674968439183967138440869454732535126716958401 * 853068315294517920281649 := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogP4 * (q11EdgeS002G031082P04LogY ^ 2)) = N3.frac (28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449) (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449 : Int) * 451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 = (28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449 : Int) * 451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 := rfl
  have hBridge19 : (q11EdgeS002G031082P04LogP4 * (q11EdgeS002G031082P04LogY ^ 2)) = q11EdgeS002G031082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 4 q11EdgeS002G031082P04LogP4 q11EdgeS002G031082P04LogP5 q11EdgeS002G031082P04LogP4_exact hBridge19
theorem q11EdgeS002G031082P04LogP6_exact : (q11EdgeS002G031082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P04LogP6 := by
  have hBridge1 : q11EdgeS002G031082P04LogP6 = N3.frac (877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561) (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601) := rfl
  have hBridge2 : q11EdgeS002G031082P04LogP5 = N3.frac (28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449) (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249) := rfl
  have hBridge3 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hInt4 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge8 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge10 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge9.trans hBridge8
  have hInt11 : (451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28348258650459940003111200153616955905443753287983701047579976944441213525009258549296342991468934369096494366449 : Int) * (30938929106315178685489 : Int) * (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 : Int) = (877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561 : Int) * 451771737546793152223496661349414986459429693109978739606059342862602529051917773334591600840027969743117893750536683249 * 853068315294517920281649 := rfl
  have hBridge15 : (q11EdgeS002G031082P04LogP5 * (q11EdgeS002G031082P04LogY ^ 2)) = N3.frac (877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561) (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561 : Int) * 385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 = (877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561 : Int) * 385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 := rfl
  have hBridge19 : (q11EdgeS002G031082P04LogP5 * (q11EdgeS002G031082P04LogY ^ 2)) = q11EdgeS002G031082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04LogY ^ 2) 5 q11EdgeS002G031082P04LogP5 q11EdgeS002G031082P04LogP6 q11EdgeS002G031082P04LogP5_exact hBridge19
def q11EdgeS002G031082P04LogPositive : QI := ⟨((1100286404317 : Rat) / 1099511627776), ((550143203149 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082P04LogPositive_exact : logPos q11EdgeS002G031082P04LogArgument q11EdgeS002G031082P04LogK = q11EdgeS002G031082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P04LogArgument q11EdgeS002G031082P04LogK q11EdgeS002G031082P04LogDown q11EdgeS002G031082P04LogUp q11EdgeS002G031082P04LogY q11EdgeS002G031082P04LogH0 q11EdgeS002G031082P04LogP6 q11EdgeS002G031082P04LogPositive
    q11EdgeS002G031082P04LogDown_exact q11EdgeS002G031082P04LogUp_exact q11EdgeS002G031082P04LogY_exact q11EdgeS002G031082P04LogH0_exact q11EdgeS002G031082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P04LogDown = N3.frac (373861160455) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P04LogUp = N3.frac (747722320911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P04LogY = N3.frac (-175894653433) (923616974343) := rfl
  have hBridge7 : q11EdgeS002G031082P04LogH0 = N3.frac (8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588) (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565) := rfl
  have hBridge8 : q11EdgeS002G031082P04LogP6 = N3.frac (877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561) (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (373861160455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373861160454 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923616974343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923616974342 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175894653433 : Int) * 1 < (0 : Int) * 923616974343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175894653432 rfl
  have hBridge16 : q11EdgeS002G031082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082P04LogY) = N3.frac (175894653433) (923616974343) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175894653433) (923616974343))
  have hInt18 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175894653433 : Int) * (8384848010471222507614691205319943197533923801104912398252960430365045357259231919332373269706917659783656234006574082588 : Int) * (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 : Int) = (-1474849934890215237996715313059064454613475387255978588764529349565322182792438269190739209012491319250313615038196297300456179724604 : Int) * 923616974343 * 8282481855024541124097438791405941418422877707016276892777754619147713032618492511134179348733846111957161385426505859565 := rfl
  have hBridge22 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0) = N3.frac (-1474849934890215237996715313059064454613475387255978588764529349565322182792438269190739209012491319250313615038196297300456179724604) (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1474849934890215237996715313059064454613475387255978588764529349565322182792438269190739209012491319250313615038196297300456179724604 : Int) * (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 : Int) = (-2949699869780430475993430626118128909226950774511957177529058699130644365584876538381478418024982638500627230076392594600912359449208 : Int) * 1 * 7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) = N3.frac (-2949699869780430475993430626118128909226950774511957177529058699130644365584876538381478418024982638500627230076392594600912359449208) (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355954736179779809348208952227292865773689118158766455034384543513331641341204054698645172540166814091571437126622793732785151073916156684063508486955751143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175894653433 : Int) * (877064764674066084946624978002765702872762489478581566335107964104614615412815716714752348134239079736809333152325442603609489684758561 : Int) * (355954736179779809348208952227292865773689118158766455034384543513331641341204054698645172540166814091571437126622793732785151073916156684063508486955751143 : Int) = (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913 : Int) * 923616974343 * 385392155046719940605145280276895425092863210363557452203865990673538235060825592918111522460234215972422244643678412757281629926139228380397601 := rfl
  have hBridge32 : ((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) = N3.frac (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913) (355954736179779809348208952227292865773689118158766455034384543513331641341204054698645172540166814091571437126622793732785151073916156684063508486955751143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923616974343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175894653433 : Int) * (-175894653433 : Int) * (853068315294517920281649 : Int) = (30938929106315178685489 : Int) * 923616974343 * 923616974343 := rfl
  have hBridge37 : (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) = N3.frac (30938929106315178685489) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082P04LogY ^ 2) = (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogY) := pow_two q11EdgeS002G031082P04LogY
  have hBridge39 : (q11EdgeS002G031082P04LogY ^ 2) = N3.frac (30938929106315178685489) (853068315294517920281649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 853068315294517920281649 - (30938929106315178685489 : Int) * 1) * (853068315294517920281649 : Int) = (822129386188202741596160 : Int) * 1 * 853068315294517920281649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2)) = N3.frac (822129386188202741596160) (853068315294517920281649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (355954736179779809348208952227292865773689118158766455034384543513331641341204054698645172540166814091571437126622793732785151073916156684063508486955751143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (853068315294517920281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (343045033462804333190359637613639926845708335231194417528787706138915127148507136199081221137749758470886692413714847783997537945388611571846022832450437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (822129386188202741596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913 : Int) * 853068315294517920281649 * (343045033462804333190359637613639926845708335231194417528787706138915127148507136199081221137749758470886692413714847783997537945388611571846022832450437120 : Int) = (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913 : Int) * 355954736179779809348208952227292865773689118158766455034384543513331641341204054698645172540166814091571437126622793732785151073916156684063508486955751143 * (822129386188202741596160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))) = N3.frac (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913) (343045033462804333190359637613639926845708335231194417528787706138915127148507136199081221137749758470886692413714847783997537945388611571846022832450437120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (343045033462804333190359637613639926845708335231194417528787706138915127148507136199081221137749758470886692413714847783997537945388611571846022832450437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913 : Int) * (171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 : Int) = (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913 : Int) * 1 * 343045033462804333190359637613639926845708335231194417528787706138915127148507136199081221137749758470886692413714847783997537945388611571846022832450437120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2)))) = N3.frac (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913) (171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G031082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G031082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G031082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747722320911 : Int) * 549755813888 - (373861160455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G031082P04LogUp - q11EdgeS002G031082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747722320910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373861160455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (747722320910 : Int) = (1 : Int) * 1099511627776 * (373861160455 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082P04LogUp - q11EdgeS002G031082P04LogDown) / q11EdgeS002G031082P04LogDown) = N3.frac (1) (747722320910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2949699869780430475993430626118128909226950774511957177529058699130644365584876538381478418024982638500627230076392594600912359449208 : Int) * 171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 - (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913 : Int) * 7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795) * (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 : Int) = (-727510484711583090353850112999170924299582268288188074817797631544160137558411101322214326872664440011642919409356996063012426860329784484482383029633041427 : Int) * 7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 * 171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) = N3.frac (-727510484711583090353850112999170924299582268288188074817797631544160137558411101322214326872664440011642919409356996063012426860329784484482383029633041427) (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-727510484711583090353850112999170924299582268288188074817797631544160137558411101322214326872664440011642919409356996063012426860329784484482383029633041427 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160) * (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 : Int) = (180061072400722597502217859017616001063334526040027518618343365951854322844951172048697031836576234379568282618021923840338142243990284596255064620985102571126834104178269 : Int) * 1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) + ((q11EdgeS002G031082P04LogK : Rat) * L2.lo)) = N3.frac (180061072400722597502217859017616001063334526040027518618343365951854322844951172048697031836576234379568282618021923840338142243990284596255064620985102571126834104178269) (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2949699869780430475993430626118128909226950774511957177529058699130644365584876538381478418024982638500627230076392594600912359449208 : Int) * 171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 + (154271002820640555214625738808817721822303210582157413486936115286819391934063800718236869593494947091470930508028121124790224382970595509374789913 : Int) * 7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795) * (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 : Int) = (-727510481317621028299757898277404670505592388197517442010334534831565601248384478772810711071453308954754083396996524886393762114944848059129281823387663341 : Int) * 7649840830988564645050852503233994323957244066645479285960095150074503004575120919763554969369869193923247832838583396605985766140795 * 171522516731402166595179818806819963422854167615597208764393853069457563574253568099540610568874879235443346206857423891998768972694305785923011416225218560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) = N3.frac (-727510481317621028299757898277404670505592388197517442010334534831565601248384478772810711071453308954754083396996524886393762114944848059129281823387663341) (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747722320910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (377349536809084766509395601375003919530279168754313859281666476752806639863357849818989343251524734317975361655086332562397291739927472729030625115695480832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-727510481317621028299757898277404670505592388197517442010334534831565601248384478772810711071453308954754083396996524886393762114944848059129281823387663341 : Int) * 747722320910 + (1 : Int) * 1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160) * (377349536809084766509395601375003919530279168754313859281666476752806639863357849818989343251524734317975361655086332562397291739927472729030625115695480832 : Int) = (-145502096263019540323293126942513634111230840035302333956214249640856059785590600166188066575624986394146077557494180143341171512365359147619783246114609353 : Int) * 1886747684045423832546978006875019597651395843771569296408332383764033199316789249094946716257623671589876808275431662811986458699637363645153125578477404160 * 747722320910 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) + ((q11EdgeS002G031082P04LogUp - q11EdgeS002G031082P04LogDown) / q11EdgeS002G031082P04LogDown)) = N3.frac (-145502096263019540323293126942513634111230840035302333956214249640856059785590600166188066575624986394146077557494180143341171512365359147619783246114609353) (377349536809084766509395601375003919530279168754313859281666476752806639863357849818989343251524734317975361655086332562397291739927472729030625115695480832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (377349536809084766509395601375003919530279168754313859281666476752806639863357849818989343251524734317975361655086332562397291739927472729030625115695480832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-145502096263019540323293126942513634111230840035302333956214249640856059785590600166188066575624986394146077557494180143341171512365359147619783246114609353 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 377349536809084766509395601375003919530279168754313859281666476752806639863357849818989343251524734317975361655086332562397291739927472729030625115695480832) * (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 : Int) = (180061072724636685631371871092534137794341341390123882089568072127412696985049244602217430967700071520519670505442706186060943730487577312472815143260957577277108977068451 : Int) * 377349536809084766509395601375003919530279168754313859281666476752806639863357849818989343251524734317975361655086332562397291739927472729030625115695480832 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) + ((q11EdgeS002G031082P04LogUp - q11EdgeS002G031082P04LogDown) / q11EdgeS002G031082P04LogDown)) + ((q11EdgeS002G031082P04LogK : Rat) * L2.hi)) = N3.frac (180061072724636685631371871092534137794341341390123882089568072127412696985049244602217430967700071520519670505442706186060943730487577312472815143260957577277108977068451) (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1100286404317 : Int) * 179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 ≤ (180061072400722597502217859017616001063334526040027518618343365951854322844951172048697031836576234379568282618021923840338142243990284596255064620985102571126834104178269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178191527936965128361131293834307569262701477890232066123870214689673525177709497631219135755027090014298464384822677275562744742097250269331879752516184438559311075999744 rfl
  have hInt115 : (180061072400722597502217859017616001063334526040027518618343365951854322844951172048697031836576234379568282618021923840338142243990284596255064620985102571126834104178269 : Int) * 1099511627776 < ((1100286404317 : Int)+1) * 179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1742752844344364946647828220271173494275207039765310929231552255596364588677416535703120357798653812555937039149611124323048819803590837574355520699815561440688924000255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) + ((q11EdgeS002G031082P04LogK : Rat) * L2.lo))) = N3.frac (1100286404317) 1099511627776 := root129_rdn_cert (1100286404317 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1100286406298 : Int)-1) * 179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 < (180061072724636685631371871092534137794341341390123882089568072127412696985049244602217430967700071520519670505442706186060943730487577312472815143260957577277108977068451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55621879409014717252869404822635907383181235199847924337879239542547813332982375008338271442640758226977876116772699199242291204159169407585524699283401199874815584894975 rfl
  have hInt119 : (180061072724636685631371871092534137794341341390123882089568072127412696985049244602217430967700071520519670505442706186060943730487577312472815143260957577277108977068451 : Int) * 1099511627776 ≤ (1100286406298 : Int) * 179934280781309493307779122054578742756976684929997377053101766945269889766386914166922256112825743826854401423972288399885793561900841106906235273216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124312401372294776054909717231942835373795449730149452715222527402722076433404539158583984670184985599876525307199589200643502357741671699320710573932598800125184415105024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) + ((q11EdgeS002G031082P04LogUp - q11EdgeS002G031082P04LogDown) / q11EdgeS002G031082P04LogDown)) + ((q11EdgeS002G031082P04LogK : Rat) * L2.hi))) = N3.frac (1100286406298) 1099511627776 := root129_rup_cert (1100286406298 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082P04LogPositive.lo = N3.frac (1100286404317) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G031082P04LogPositive.hi = N3.frac (550143203149) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1100286404317 : Int) * 1099511627776 = (1100286404317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) + ((q11EdgeS002G031082P04LogK : Rat) * L2.lo))) = q11EdgeS002G031082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1100286406298 : Int) * 549755813888 = (550143203149 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082P04LogY * q11EdgeS002G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P04LogY) * q11EdgeS002G031082P04LogP6) / ((1 : Rat) - (q11EdgeS002G031082P04LogY ^ 2))))) + ((q11EdgeS002G031082P04LogUp - q11EdgeS002G031082P04LogDown) / q11EdgeS002G031082P04LogDown)) + ((q11EdgeS002G031082P04LogK : Rat) * L2.hi))) = q11EdgeS002G031082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082P04LogValue : QI := ⟨((1100286404317 : Rat) / 1099511627776), ((550143203149 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082P04LogValue_exact : logI q11EdgeS002G031082P04LogArgument = q11EdgeS002G031082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P04LogArgument q11EdgeS002G031082P04LogK q11EdgeS002G031082P04LogPositive q11EdgeS002G031082P04LogValue q11EdgeS002G031082P04LogK_exact q11EdgeS002G031082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P04LogArgument = N3.frac (176661018949256114938756781154272189161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (176661018949256114938756781154272189161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176661018949256114938756781154272189160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P04LogPositive.lo = N3.frac (1100286404317) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082P04LogPositive.hi = N3.frac (550143203149) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G031082P04LogValue.lo = N3.frac (1100286404317) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082P04LogValue.hi = N3.frac (550143203149) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1100286404317 : Int) * 1099511627776 = (1100286404317 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082P04LogPositive.lo = q11EdgeS002G031082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (550143203149 : Int) * 549755813888 = (550143203149 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G031082P04LogPositive.hi = q11EdgeS002G031082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P04AtanMagnitude : Rat := ((13198272705001537619 : Rat) / 1570546578000000000)
def q11EdgeS002G031082P04AtanReduced : Rat := ((1570546578000000000 : Rat) / 13198272705001537619)
def q11EdgeS002G031082P04AtanRatio : Rat := ((1570546578000000000 : Rat) / 13198272705001537619)
def q11EdgeS002G031082P04AtanDown : Rat := ((130837895463 : Rat) / 1099511627776)
def q11EdgeS002G031082P04AtanUp : Rat := ((16354736933 : Rat) / 137438953472)
def q11EdgeS002G031082P04AtanIndex : Nat := 0
theorem q11EdgeS002G031082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P04AtanArgument = q11EdgeS002G031082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P04AtanArgument = N3.frac (13198272705001537619) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (13198272705001537619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13198272705001537619 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P04AtanMagnitude = N3.frac (13198272705001537619) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13198272705001537619 : Int) * 1570546578000000000 = (13198272705001537619 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082P04AtanArgument = q11EdgeS002G031082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P04AtanMagnitude = q11EdgeS002G031082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P04AtanMagnitude = N3.frac (13198272705001537619) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (13198272705001537619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11627726127001537618 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (13198272705001537619 : Int) = (1570546578000000000 : Int) * 1 * (13198272705001537619 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P04AtanMagnitude) = N3.frac (1570546578000000000) (13198272705001537619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P04AtanReduced = N3.frac (1570546578000000000) (13198272705001537619) := rfl
  have hInt14 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 13198272705001537619 = (1570546578000000000 : Int) * 13198272705001537619 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P04AtanMagnitude) = q11EdgeS002G031082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P04AtanIndex_exact : atIdx q11EdgeS002G031082P04AtanReduced = q11EdgeS002G031082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P04AtanReduced = N3.frac (1570546578000000000) (13198272705001537619) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (13198272705001537619 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13198272705001537618 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1570546578000000000 : Int) * 8 < (1 : Int) * 13198272705001537619 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633900081001537618 rfl
  have hBridge13 : q11EdgeS002G031082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082P04AtanIndex]
theorem q11EdgeS002G031082P04AtanRatio_exact : (q11EdgeS002G031082P04AtanReduced - (q11EdgeS002G031082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P04AtanReduced * ((q11EdgeS002G031082P04AtanIndex : Rat) / 4)) = q11EdgeS002G031082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P04AtanReduced = N3.frac (1570546578000000000) (13198272705001537619) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 1 - (0 : Int) * 13198272705001537619) * (13198272705001537619 : Int) = (1570546578000000000 : Int) * 13198272705001537619 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082P04AtanReduced - ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1570546578000000000) (13198272705001537619) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13198272705001537619 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082P04AtanReduced * ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P04AtanReduced * ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1570546578000000000 : Int) * 1 * (13198272705001537619 : Int) = (1570546578000000000 : Int) * 13198272705001537619 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P04AtanReduced - ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P04AtanReduced * ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1570546578000000000) (13198272705001537619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P04AtanRatio = N3.frac (1570546578000000000) (13198272705001537619) := rfl
  have hInt35 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13198272705001537619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1570546578000000000 : Int) * 13198272705001537619 = (1570546578000000000 : Int) * 13198272705001537619 := rfl
  have hBridge38 : ((q11EdgeS002G031082P04AtanReduced - ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P04AtanReduced * ((q11EdgeS002G031082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P04AtanDown_exact : rdn q11EdgeS002G031082P04AtanRatio = q11EdgeS002G031082P04AtanDown := by
  have hBridge1 : q11EdgeS002G031082P04AtanRatio = N3.frac (1570546578000000000) (13198272705001537619) := rfl
  have hInt2 : 0 < (13198272705001537619 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (130837895463 : Int) * 13198272705001537619 ≤ (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5649134279016077403 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 < ((130837895463 : Int)+1) * 13198272705001537619 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549138425985460215 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P04AtanRatio) = N3.frac (130837895463) 1099511627776 := root129_rdn_cert (130837895463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130837895463 : Int) * 1099511627776 = (130837895463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P04AtanRatio) = q11EdgeS002G031082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P04AtanUp_exact : rup q11EdgeS002G031082P04AtanRatio = q11EdgeS002G031082P04AtanUp := by
  have hBridge1 : q11EdgeS002G031082P04AtanRatio = N3.frac (1570546578000000000) (13198272705001537619) := rfl
  have hInt2 : 0 < (13198272705001537619 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((130837895464 : Int)-1) * 13198272705001537619 < (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5649134279016077402 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 ≤ (130837895464 : Int) * 13198272705001537619 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7549138425985460216 rfl
  have hBridge5 : (rup q11EdgeS002G031082P04AtanRatio) = N3.frac (130837895464) 1099511627776 := root129_rup_cert (130837895464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P04AtanUp = N3.frac (16354736933) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130837895464 : Int) * 137438953472 = (16354736933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P04AtanRatio) = q11EdgeS002G031082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P04AtanH0 : Rat := ((89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G031082P04AtanH1 : Rat := ((74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G031082P04AtanH2 : Rat := ((12244197226845456864334897073943288795081956526467991860454368459644579687 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G031082P04AtanH3 : Rat := ((1445591960351629673439314400275478982177663320021 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G031082P04AtanH4 : Rat := ((1194919729250748970718965 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G031082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P04AtanP1 : Rat := ((17118554889186915984369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082P04AtanP2 : Rat := ((293044921494105265397139322645294632252328161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082P04AtanP3 : Rat := ((5016505573594311655610248890196369129997432461332404902805334515409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082P04AtanP4 : Rat := ((85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082P04AtanP5 : Rat := ((1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082P04AtanP6 : Rat := ((25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082P04AtanH6_exact : hsum (-q11EdgeS002G031082P04AtanDown ^ 2) 6 0 = q11EdgeS002G031082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge8 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (-17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P04AtanH5_exact : hsum (-q11EdgeS002G031082P04AtanDown ^ 2) 5 1 = q11EdgeS002G031082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge8 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (-17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17118554889186915984369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH6)) = q11EdgeS002G031082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P04AtanDown ^ 2) 5 0 q11EdgeS002G031082P04AtanH6 q11EdgeS002G031082P04AtanH5 q11EdgeS002G031082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6dcc7ee71f04c534 : q11EdgeS002G031082P04AtanH4 = N3.frac (1194919729250748970718965) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanH4_exact : hsum (-q11EdgeS002G031082P04AtanDown ^ 2) 4 2 = q11EdgeS002G031082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge8 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (-17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P04AtanH4 = N3.frac (1194919729250748970718965) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6dcc7ee71f04c534
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17118554889186915984369 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1556232262653355998579 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH5) = N3.frac (-1556232262653355998579) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1556232262653355998579 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1194919729250748970718965 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH5)) = N3.frac (1194919729250748970718965) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1194919729250748970718965 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1194919729250748970718965 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH5)) = q11EdgeS002G031082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P04AtanDown ^ 2) 4 1 q11EdgeS002G031082P04AtanH5 q11EdgeS002G031082P04AtanH4 q11EdgeS002G031082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a752ac0e6eb7e114 : q11EdgeS002G031082P04AtanH3 = N3.frac (1445591960351629673439314400275478982177663320021) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanH3_exact : hsum (-q11EdgeS002G031082P04AtanDown ^ 2) 3 3 = q11EdgeS002G031082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge8 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (-17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P04AtanH3 = N3.frac (1445591960351629673439314400275478982177663320021) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a752ac0e6eb7e114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P04AtanH4 = N3.frac (1194919729250748970718965) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6dcc7ee71f04c534
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17118554889186915984369 : Int) * (1194919729250748970718965 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-2272810997039034966338633205829148211181317565 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH4) = N3.frac (-2272810997039034966338633205829148211181317565) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-2272810997039034966338633205829148211181317565 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1445591960351629673439314400275478982177663320021 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH4)) = N3.frac (1445591960351629673439314400275478982177663320021) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1445591960351629673439314400275478982177663320021 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1445591960351629673439314400275478982177663320021 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH4)) = q11EdgeS002G031082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P04AtanDown ^ 2) 3 2 q11EdgeS002G031082P04AtanH4 q11EdgeS002G031082P04AtanH3 q11EdgeS002G031082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0db46d61d767dc9a : q11EdgeS002G031082P04AtanH2 = N3.frac (12244197226845456864334897073943288795081956526467991860454368459644579687) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanH2_exact : hsum (-q11EdgeS002G031082P04AtanDown ^ 2) 2 4 = q11EdgeS002G031082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge8 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (-17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P04AtanH2 = N3.frac (12244197226845456864334897073943288795081956526467991860454368459644579687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0db46d61d767dc9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P04AtanH3 = N3.frac (1445591960351629673439314400275478982177663320021) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a752ac0e6eb7e114
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-17118554889186915984369 : Int) * (1445591960351629673439314400275478982177663320021 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-24746445320646688549637086251428163142086150332268169279374989880751749 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH3) = N3.frac (-24746445320646688549637086251428163142086150332268169279374989880751749) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-24746445320646688549637086251428163142086150332268169279374989880751749 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12244197226845456864334897073943288795081956526467991860454368459644579687 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH3)) = N3.frac (12244197226845456864334897073943288795081956526467991860454368459644579687) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12244197226845456864334897073943288795081956526467991860454368459644579687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12244197226845456864334897073943288795081956526467991860454368459644579687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH3)) = q11EdgeS002G031082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P04AtanDown ^ 2) 2 3 q11EdgeS002G031082P04AtanH3 q11EdgeS002G031082P04AtanH2 q11EdgeS002G031082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2be1032a25ca8ae2 : q11EdgeS002G031082P04AtanH1 = N3.frac (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanH1_exact : hsum (-q11EdgeS002G031082P04AtanDown ^ 2) 1 5 = q11EdgeS002G031082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge8 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (-17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P04AtanH1 = N3.frac (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2be1032a25ca8ae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P04AtanH2 = N3.frac (12244197226845456864334897073943288795081956526467991860454368459644579687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0db46d61d767dc9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17118554889186915984369 : Int) * (12244197226845456864334897073943288795081956526467991860454368459644579687 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-209602962301784173829862760600896366286843553657468091794968563657623626767484632607070866912503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH2) = N3.frac (-209602962301784173829862760600896366286843553657468091794968563657623626767484632607070866912503) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-209602962301784173829862760600896366286843553657468091794968563657623626767484632607070866912503 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH2)) = N3.frac (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH2)) = q11EdgeS002G031082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P04AtanDown ^ 2) 1 4 q11EdgeS002G031082P04AtanH2 q11EdgeS002G031082P04AtanH1 q11EdgeS002G031082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b91366b0b49b030 : q11EdgeS002G031082P04AtanH0 = N3.frac (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanH0_exact : hsum (-q11EdgeS002G031082P04AtanDown ^ 2) 0 6 = q11EdgeS002G031082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge8 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (-17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P04AtanH0 = N3.frac (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b91366b0b49b030
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P04AtanH1 = N3.frac (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2be1032a25ca8ae2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17118554889186915984369 : Int) * (74130737370326500362336171434131634912234127621510442672761550582804819522019965352982460442042651 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-423003698883277978683834843757149713650831354764067032955242355303762137044079089844954752942200771855362247994915774073 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH1) = N3.frac (-423003698883277978683834843757149713650831354764067032955242355303762137044079089844954752942200771855362247994915774073) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-423003698883277978683834843757149713650831354764067032955242355303762137044079089844954752942200771855362247994915774073 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH1)) = N3.frac (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P04AtanDown ^ 2)) * q11EdgeS002G031082P04AtanH1)) = q11EdgeS002G031082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P04AtanDown ^ 2) 0 5 q11EdgeS002G031082P04AtanH1 q11EdgeS002G031082P04AtanH0 q11EdgeS002G031082P04AtanH1_exact hBridge33
theorem q11EdgeS002G031082P04AtanP0_exact : (q11EdgeS002G031082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_75a0baae699b60a3 : q11EdgeS002G031082P04AtanP1 = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanP1_exact : (q11EdgeS002G031082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P04AtanP1 = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75a0baae699b60a3
  have hBridge2 : q11EdgeS002G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge10 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17118554889186915984369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04AtanP0 * (q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17118554889186915984369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17118554889186915984369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P04AtanP0 * (q11EdgeS002G031082P04AtanDown ^ 2)) = q11EdgeS002G031082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04AtanDown ^ 2) 0 q11EdgeS002G031082P04AtanP0 q11EdgeS002G031082P04AtanP1 q11EdgeS002G031082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed7044642a8f0933 : q11EdgeS002G031082P04AtanP2 = N3.frac (293044921494105265397139322645294632252328161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanP2_exact : (q11EdgeS002G031082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P04AtanP2 = N3.frac (293044921494105265397139322645294632252328161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed7044642a8f0933
  have hBridge2 : q11EdgeS002G031082P04AtanP1 = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75a0baae699b60a3
  have hBridge3 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge10 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17118554889186915984369 : Int) * (17118554889186915984369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (293044921494105265397139322645294632252328161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04AtanP1 * (q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (293044921494105265397139322645294632252328161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293044921494105265397139322645294632252328161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (293044921494105265397139322645294632252328161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P04AtanP1 * (q11EdgeS002G031082P04AtanDown ^ 2)) = q11EdgeS002G031082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04AtanDown ^ 2) 1 q11EdgeS002G031082P04AtanP1 q11EdgeS002G031082P04AtanP2 q11EdgeS002G031082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4749189a60796b6 : q11EdgeS002G031082P04AtanP3 = N3.frac (5016505573594311655610248890196369129997432461332404902805334515409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanP3_exact : (q11EdgeS002G031082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P04AtanP3 = N3.frac (5016505573594311655610248890196369129997432461332404902805334515409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4749189a60796b6
  have hBridge2 : q11EdgeS002G031082P04AtanP2 = N3.frac (293044921494105265397139322645294632252328161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed7044642a8f0933
  have hBridge3 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge10 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293044921494105265397139322645294632252328161 : Int) * (17118554889186915984369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5016505573594311655610248890196369129997432461332404902805334515409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04AtanP2 * (q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (5016505573594311655610248890196369129997432461332404902805334515409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5016505573594311655610248890196369129997432461332404902805334515409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5016505573594311655610248890196369129997432461332404902805334515409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P04AtanP2 * (q11EdgeS002G031082P04AtanDown ^ 2)) = q11EdgeS002G031082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04AtanDown ^ 2) 2 q11EdgeS002G031082P04AtanP2 q11EdgeS002G031082P04AtanP3 q11EdgeS002G031082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_372542e9cb05a633 : q11EdgeS002G031082P04AtanP4 = N3.frac (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanP4_exact : (q11EdgeS002G031082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P04AtanP4 = N3.frac (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_372542e9cb05a633
  have hBridge2 : q11EdgeS002G031082P04AtanP3 = N3.frac (5016505573594311655610248890196369129997432461332404902805334515409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4749189a60796b6
  have hBridge3 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge10 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5016505573594311655610248890196369129997432461332404902805334515409 : Int) * (17118554889186915984369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04AtanP3 * (q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P04AtanP3 * (q11EdgeS002G031082P04AtanDown ^ 2)) = q11EdgeS002G031082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04AtanDown ^ 2) 3 q11EdgeS002G031082P04AtanP3 q11EdgeS002G031082P04AtanP4 q11EdgeS002G031082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c3b62c3af2fd511 : q11EdgeS002G031082P04AtanP5 = N3.frac (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanP5_exact : (q11EdgeS002G031082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P04AtanP5 = N3.frac (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c3b62c3af2fd511
  have hBridge2 : q11EdgeS002G031082P04AtanP4 = N3.frac (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_372542e9cb05a633
  have hBridge3 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge10 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85875326013486318172117466154345238733082368148032297617998369975761123655133004833641921 : Int) * (17118554889186915984369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04AtanP4 * (q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P04AtanP4 * (q11EdgeS002G031082P04AtanDown ^ 2)) = q11EdgeS002G031082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04AtanDown ^ 2) 4 q11EdgeS002G031082P04AtanP4 q11EdgeS002G031082P04AtanP5 q11EdgeS002G031082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fe63d40622fe6bdb : q11EdgeS002G031082P04AtanP6 = N3.frac (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanP6_exact : (q11EdgeS002G031082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P04AtanP6 = N3.frac (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe63d40622fe6bdb
  have hBridge2 : q11EdgeS002G031082P04AtanP5 = N3.frac (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c3b62c3af2fd511
  have hBridge3 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130837895463 : Int) * (130837895463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17118554889186915984369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P04AtanDown ^ 2) = (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanDown) := pow_two q11EdgeS002G031082P04AtanDown
  have hBridge10 : (q11EdgeS002G031082P04AtanDown ^ 2) = N3.frac (17118554889186915984369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1470061481988686562974730581449413584063416820484658561406436159162269334098167494938202255288002783750979132849 : Int) * (17118554889186915984369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P04AtanP5 * (q11EdgeS002G031082P04AtanDown ^ 2)) = N3.frac (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P04AtanP5 * (q11EdgeS002G031082P04AtanDown ^ 2)) = q11EdgeS002G031082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P04AtanDown ^ 2) 5 q11EdgeS002G031082P04AtanP5 q11EdgeS002G031082P04AtanP6 q11EdgeS002G031082P04AtanP5_exact hBridge19
def q11EdgeS002G031082P04AtanSeries : QI := ⟨((184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Rat) / (455 * 2 ^ 520)), ((184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G031082P04AtanShifted : QI := ⟨((184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Rat) / (455 * 2 ^ 520)), ((184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G031082P04AtanPositive : QI := ⟨((43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743 : Rat) / (8678436279296875 * 2 ^ 520)), ((43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G031082P04AtanValue : QI := ⟨((1596883297187 : Rat) / 1099511627776), ((1596883297189 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c7f04058243d69a8 : q11EdgeS002G031082P04AtanSeries.lo = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf8e775107bfb1ff : q11EdgeS002G031082P04AtanSeries.hi = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanSeries_exact : atser q11EdgeS002G031082P04AtanRatio = q11EdgeS002G031082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P04AtanRatio q11EdgeS002G031082P04AtanDown q11EdgeS002G031082P04AtanUp q11EdgeS002G031082P04AtanH0 q11EdgeS002G031082P04AtanP6 q11EdgeS002G031082P04AtanSeries
    q11EdgeS002G031082P04AtanDown_exact q11EdgeS002G031082P04AtanUp_exact q11EdgeS002G031082P04AtanH0_exact q11EdgeS002G031082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P04AtanDown = N3.frac (130837895463) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082P04AtanUp = N3.frac (16354736933) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G031082P04AtanH0 = N3.frac (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b91366b0b49b030
  have hBridge7 : q11EdgeS002G031082P04AtanP6 = N3.frac (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe63d40622fe6bdb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (130837895463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130837895463 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (130837895463 : Int) * (89955742034158522659273336176348265887888871394258755916117835123618904633545362722192632611862623328401248771051246494087 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (11769619972561827762864521526184310545320933033243078164925458108693919926694374490914656775819646564758307705625460209409200153627281 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanH0) = N3.frac (11769619972561827762864521526184310545320933033243078164925458108693919926694374490914656775819646564758307705625460209409200153627281) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (130837895463 : Int) * (25165328169902793794288546891168496691156001369195501051782296547161795301342930707402106084326679056196306469090055951545048858437281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3292578576385830837328770024604877407996330303767885835022998665471620822984510951409129396167170297096563848209515381321072095875444457019956103 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanP6) = N3.frac (3292578576385830837328770024604877407996330303767885835022998665471620822984510951409129396167170297096563848209515381321072095875444457019956103) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3292578576385830837328770024604877407996330303767885835022998665471620822984510951409129396167170297096563848209515381321072095875444457019956103 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3292578576385830837328770024604877407996330303767885835022998665471620822984510951409129396167170297096563848209515381321072095875444457019956103 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanP6) / (13 : Rat)) = N3.frac (3292578576385830837328770024604877407996330303767885835022998665471620822984510951409129396167170297096563848209515381321072095875444457019956103) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((11769619972561827762864521526184310545320933033243078164925458108693919926694374490914656775819646564758307705625460209409200153627281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3292578576385830837328770024604877407996330303767885835022998665471620822984510951409129396167170297096563848209515381321072095875444457019956103 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanH0) - ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanP6) / (13 : Rat))) = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((11769619972561827762864521526184310545320933033243078164925458108693919926694374490914656775819646564758307705625460209409200153627281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3292578576385830837328770024604877407996330303767885835022998665471620822984510951409129396167170297096563848209515381321072095875444457019956103 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (184971767134581460817259613418743605656805444016590666160800538170582093849847027975894121452212316372000364458480056610937675497198975265478129539585004700533 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanH0) + ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanP6) / (13 : Rat))) = N3.frac (184971767134581460817259613418743605656805444016590666160800538170582093849847027975894121452212316372000364458480056610937675497198975265478129539585004700533) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16354736933 : Int) * 1099511627776 - (130837895463 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G031082P04AtanUp - q11EdgeS002G031082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((184971767134581460817259613418743605656805444016590666160800538170582093849847027975894121452212316372000364458480056610937675497198975265478129539585004700533 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanH0) + ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P04AtanUp - q11EdgeS002G031082P04AtanDown)) = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082P04AtanSeries.lo = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7f04058243d69a8
  have hBridge52 : q11EdgeS002G031082P04AtanSeries.hi = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8e775107bfb1ff
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanH0) - ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanP6) / (13 : Rat))) = q11EdgeS002G031082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanH0) + ((q11EdgeS002G031082P04AtanDown * q11EdgeS002G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P04AtanUp - q11EdgeS002G031082P04AtanDown)) = q11EdgeS002G031082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7f1ba67aa26ca8b2 : q11EdgeS002G031082P04AtanShifted.lo = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63f44ecfc69220cd : q11EdgeS002G031082P04AtanShifted.hi = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanShifted_exact : atanS q11EdgeS002G031082P04AtanReduced = q11EdgeS002G031082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P04AtanReduced q11EdgeS002G031082P04AtanRatio q11EdgeS002G031082P04AtanIndex q11EdgeS002G031082P04AtanSeries q11EdgeS002G031082P04AtanShifted
    q11EdgeS002G031082P04AtanIndex_exact q11EdgeS002G031082P04AtanRatio_exact q11EdgeS002G031082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P04AtanSeries.lo = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7f04058243d69a8
  have hBridge5 : q11EdgeS002G031082P04AtanSeries.hi = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8e775107bfb1ff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082P04AtanSeries.lo) = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082P04AtanSeries.hi) = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082P04AtanShifted.lo = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1ba67aa26ca8b2
  have hBridge17 : q11EdgeS002G031082P04AtanShifted.hi = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63f44ecfc69220cd
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082P04AtanSeries.lo) = q11EdgeS002G031082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082P04AtanSeries.hi) = q11EdgeS002G031082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39edd09ea9108c10 : q11EdgeS002G031082P04AtanPositive.lo = N3.frac (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86afb6b26af1c2aa : q11EdgeS002G031082P04AtanPositive.hi = N3.frac (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P04AtanPositive_exact : atanP q11EdgeS002G031082P04AtanMagnitude = q11EdgeS002G031082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P04AtanMagnitude q11EdgeS002G031082P04AtanReduced q11EdgeS002G031082P04AtanShifted q11EdgeS002G031082P04AtanPositive
    q11EdgeS002G031082P04AtanReduced_exact q11EdgeS002G031082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P04AtanMagnitude = N3.frac (13198272705001537619) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (13198272705001537619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11627726127001537618 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P04AtanShifted.lo = N3.frac (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1ba67aa26ca8b2
  have hBridge24 : q11EdgeS002G031082P04AtanShifted.hi = N3.frac (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63f44ecfc69220cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (184971767136001856407653389884022232396361334685706278315713100044223010266476572117057114809367055648894253305357777864597915510616404094412205709399366730613 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P04AtanShifted.hi) = N3.frac (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (184971767134350980316912605260130591755083102598030923039536786162130483943264014518285205685613677314268662537683297141563009420506500218766848427593607773323 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P04AtanShifted.lo) = N3.frac (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P04AtanPositive.lo = N3.frac (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39edd09ea9108c10
  have hBridge46 : q11EdgeS002G031082P04AtanPositive.hi = N3.frac (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86afb6b26af1c2aa
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P04AtanShifted.hi) = q11EdgeS002G031082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P04AtanShifted.lo) = q11EdgeS002G031082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P04AtanValue_exact : atanI q11EdgeS002G031082P04AtanArgument = q11EdgeS002G031082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P04AtanArgument q11EdgeS002G031082P04AtanMagnitude q11EdgeS002G031082P04AtanPositive q11EdgeS002G031082P04AtanValue
    q11EdgeS002G031082P04AtanMagnitude_exact q11EdgeS002G031082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P04AtanArgument = N3.frac (13198272705001537619) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (13198272705001537619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13198272705001537619 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P04AtanPositive.lo = N3.frac (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39edd09ea9108c10
  have hBridge10 : q11EdgeS002G031082P04AtanPositive.hi = N3.frac (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86afb6b26af1c2aa
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1596883297187 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14133366926127393332671775220623426050592431698129678922639170543302187946032426631418566860724693749236907766061535791592300036185364736670182312392705302627401502522605568 rfl
  have hInt13 : (43262596010180725040643031172474500774902304695424150538277249481770021079146760220242232801654359506449921987079818427856100730269464128935300284266605594976271317593843743 : Int) * 1099511627776 < ((1596883297187 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15654487605727497684448251020507726234579010920862210661658780906372629601250111818019190979441034080836161059499260854591576998382192340115107288670616297372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P04AtanPositive.lo) = N3.frac (1596883297187) 1099511627776 := root129_rdn_cert (1596883297187 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1596883297189 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18966893512525143992560116855175145236516195423431854549112042176273489175617843745399416312339316189446192113498854059330234910276711686839995307995674455210893466849509375 rfl
  have hInt17 : (43262596010212213003338143247560907657990800793878252864876757701222030971160286369679096977352987209046872563078637498277731220464122663016999341715096436643957836399941601 : Int) * 1099511627776 ≤ (1596883297189 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10820961019329747024559909385956007048655247195560035035185909273401328371664694704038341527826411640626876712061942586853642124290845389945294293067647144789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G031082P04AtanPositive.hi) = N3.frac (1596883297189) 1099511627776 := root129_rup_cert (1596883297189 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P04AtanValue.lo = N3.frac (1596883297187) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082P04AtanValue.hi = N3.frac (1596883297189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596883297187 : Int) * 1099511627776 = (1596883297187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P04AtanPositive.lo) = q11EdgeS002G031082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596883297189 : Int) * 1099511627776 = (1596883297189 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P04AtanPositive.hi) = q11EdgeS002G031082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P04 : EV := ⟨⟨((-588516605203 : Rat) / 1099511627776), ((-588516603579 : Rat) / 1099511627776)⟩, ⟨((1100286404317 : Rat) / 2199023255552), ((550143203149 : Rat) / 1099511627776)⟩, ⟨((1596883297187 : Rat) / 1099511627776), ((1596883297189 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082P04AtU_exact : edge q11EdgeS002G031082P04U q11EdgeS002G031082Y = q11EdgeS002G031082P04 := by
  refine q11Edge082_exact q11EdgeS002G031082P04U q11EdgeS002G031082Y q11EdgeS002G031082P04LogArgument q11EdgeS002G031082P04AtanArgument q11EdgeS002G031082P04LogValue q11EdgeS002G031082P04AtanValue q11EdgeS002G031082P04
    q11EdgeS002G031082P04LogArgument_exact q11EdgeS002G031082P04AtanArgument_exact q11EdgeS002G031082P04LogValue_exact q11EdgeS002G031082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P04U = N3.frac (13198272705001537619) (8058795039989405000) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (8058795039989405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8058795039989404999 rfl
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (13198272705001537619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13198272705001537619 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P04LogValue.lo = N3.frac (1100286404317) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082P04LogValue.hi = N3.frac (550143203149) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1100286404317 : Int) * (2199023255552 : Int) = (1100286404317 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.lo) = N3.frac (1100286404317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (550143203149 : Int) * (1099511627776 : Int) = (550143203149 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.hi) = N3.frac (550143203149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P04AtanValue.lo = N3.frac (1596883297187) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082P04AtanValue.hi = N3.frac (1596883297189) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1100286404317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1098736851235 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1098736851235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13198272705001537619 : Int) * (-1098736851235 : Int) * (3544295540932762282137485312000 : Int) = (-2900285718726847095866691821893 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2900285718726847095866691821893) (3544295540932762282137485312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1596883297187 : Int) * (13844904456768602664599552 : Int) = (3918718121659999806384375 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.lo) = N3.frac (3918718121659999806384375) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (95791771376561142760472576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2900285718726847095866691821893 : Int) * 13844904456768602664599552 + (3918718121659999806384375 : Int) * 3544295540932762282137485312000) * (95791771376561142760472576000 : Int) = (-51272807556267220146818697889 : Int) * 3544295540932762282137485312000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.lo)) = N3.frac (-51272807556267220146818697889) (95791771376561142760472576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((550143203149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-549368424627 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.hi) - (1 : Rat)) = N3.frac (-549368424627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (13198272705001537619 : Int) * (-549368424627 : Int) * (8860738852331905705343713280000 : Int) = (-7250714283744228625362706543113 : Int) * 8058795039989405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.hi) - (1 : Rat))) = N3.frac (-7250714283744228625362706543113) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1596883297189 : Int) * (13844904456768602664599552 : Int) = (3918718121664907764440625 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.hi) = N3.frac (3918718121664907764440625) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7250714283744228625362706543113 : Int) * 13844904456768602664599552 + (3918718121664907764440625 : Int) * 8860738852331905705343713280000) * (8860738852331905705343713280000 : Int) = (-4742734685878687656120706543113 : Int) * 8860738852331905705343713280000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.hi)) = N3.frac (-4742734685878687656120706543113) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (95791771376561142760472576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-588516605203 : Int) * 95791771376561142760472576000 ≤ (-51272807556267220146818697889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78705967696392379613247963136 rfl
  have hInt80 : (-51272807556267220146818697889 : Int) * 1099511627776 < ((-588516605203 : Int)+1) * 95791771376561142760472576000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17085803680168763147224612863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.lo))) = N3.frac (-588516605203) 1099511627776 := root129_rdn_cert (-588516605203 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8860738852331905705343713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-588516603579 : Int)-1) * 8860738852331905705343713280000 < (-4742734685878687656120706543113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3548402929750215293552990093311 rfl
  have hInt84 : (-4742734685878687656120706543113 : Int) * 1099511627776 ≤ (-588516603579 : Int) * 8860738852331905705343713280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5312335922581690411790723186688 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.hi))) = N3.frac (-588516603579) 1099511627776 := root129_rup_cert (-588516603579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P04.g.lo = N3.frac (-588516605203) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-588516605203 : Int) * 1099511627776 = (-588516605203 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.lo))) = q11EdgeS002G031082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P04.g.hi = N3.frac (-588516603579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-588516603579 : Int) * 1099511627776 = (-588516603579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P04AtanValue.hi))) = q11EdgeS002G031082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P04.l.lo = N3.frac (1100286404317) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1100286404317 : Int) * 2199023255552 = (1100286404317 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.lo) = q11EdgeS002G031082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P04.l.hi = N3.frac (550143203149) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (550143203149 : Int) * 1099511627776 = (550143203149 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P04LogValue.hi) = q11EdgeS002G031082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P04.a.lo = N3.frac (1596883297187) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1596883297187 : Int) * 1099511627776 = (1596883297187 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082P04AtanValue.lo = q11EdgeS002G031082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P04.a.hi = N3.frac (1596883297189) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1596883297189 : Int) * 1099511627776 = (1596883297189 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082P04AtanValue.hi = q11EdgeS002G031082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P04_exact : edge (q11EdgeS002G031082X - pinnedEdge 4) q11EdgeS002G031082Y = q11EdgeS002G031082P04 := by
  rw [q11EdgeS002G031082P04U_exact]
  exact q11EdgeS002G031082P04AtU_exact

end Li2Lean.P0.Q11Data
end
