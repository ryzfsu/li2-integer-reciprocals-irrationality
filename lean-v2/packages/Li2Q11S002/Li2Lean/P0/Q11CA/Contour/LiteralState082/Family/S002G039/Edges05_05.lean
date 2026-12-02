/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G039.Coordinates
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
def q11EdgeS002G039082P05U : Rat := ((951711959117253274453 : Rat) / 630279985254337422500)
def q11EdgeS002G039082P05LogArgument : Rat := ((923061134796969666404063147223950542449209 : Rat) / 397252859812207798741164849483943506250000)
def q11EdgeS002G039082P05AtanArgument : Rat := ((951711959117253274453 : Rat) / 131550300912500000000)
theorem q11EdgeS002G039082P05U_exact : q11EdgeS002G039082X - pinnedEdge 5 = q11EdgeS002G039082P05U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (28 : Int) * 1260559970508674845000) * (630279985254337422500 : Int) = (951711959117253274453 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 5) = N3.frac (951711959117253274453) (630279985254337422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P05U = N3.frac (951711959117253274453) (630279985254337422500) := rfl
  have hInt9 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (951711959117253274453 : Int) * 630279985254337422500 = (951711959117253274453 : Int) * 630279985254337422500 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 5) = q11EdgeS002G039082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P05LogArgument_exact : q11EdgeS002G039082P05U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P05LogArgument := by
  have hBridge1 : q11EdgeS002G039082P05U = N3.frac (951711959117253274453) (630279985254337422500) := rfl
  have hInt2 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951711959117253274453 : Int) * (951711959117253274453 : Int) * (397252859812207798741164849483943506250000 : Int) = (905755653126800368071406897223950542449209 : Int) * 630279985254337422500 * 630279985254337422500 := rfl
  have hBridge6 : (q11EdgeS002G039082P05U * q11EdgeS002G039082P05U) = N3.frac (905755653126800368071406897223950542449209) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05U ^ 2) = (q11EdgeS002G039082P05U * q11EdgeS002G039082P05U) := pow_two q11EdgeS002G039082P05U
  have hBridge8 : (q11EdgeS002G039082P05U ^ 2) = N3.frac (905755653126800368071406897223950542449209) (397252859812207798741164849483943506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt10 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52620120365000000 : Int) * (52620120365000000 : Int) * (63560457569953247798586375917430961 : Int) = (2768877067227087733225000000000000 : Int) * 252111994101734969 * 252111994101734969 := rfl
  have hBridge14 : (q11EdgeS002G039082Y * q11EdgeS002G039082Y) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G039082Y ^ 2) = (q11EdgeS002G039082Y * q11EdgeS002G039082Y) := pow_two q11EdgeS002G039082Y
  have hBridge16 : (q11EdgeS002G039082Y ^ 2) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := hBridge15.trans hBridge14
  have hInt17 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((905755653126800368071406897223950542449209 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 397252859812207798741164849483943506250000) * (397252859812207798741164849483943506250000 : Int) = (923061134796969666404063147223950542449209 : Int) * 397252859812207798741164849483943506250000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P05U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (923061134796969666404063147223950542449209) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P05LogArgument = N3.frac (923061134796969666404063147223950542449209) (397252859812207798741164849483943506250000) := rfl
  have hInt23 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (923061134796969666404063147223950542449209 : Int) * 397252859812207798741164849483943506250000 = (923061134796969666404063147223950542449209 : Int) * 397252859812207798741164849483943506250000 := rfl
  have hBridge26 : ((q11EdgeS002G039082P05U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P05AtanArgument_exact : q11EdgeS002G039082P05U / q11EdgeS002G039082Y = q11EdgeS002G039082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P05U = N3.frac (951711959117253274453) (630279985254337422500) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (951711959117253274453 : Int) * 252111994101734969 * (131550300912500000000 : Int) = (951711959117253274453 : Int) * 630279985254337422500 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P05U / q11EdgeS002G039082Y) = N3.frac (951711959117253274453) (131550300912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P05AtanArgument = N3.frac (951711959117253274453) (131550300912500000000) := rfl
  have hInt10 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (951711959117253274453 : Int) * 131550300912500000000 = (951711959117253274453 : Int) * 131550300912500000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P05U / q11EdgeS002G039082Y) = q11EdgeS002G039082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P05LogK : Int := 1
def q11EdgeS002G039082P05LogDown : Rat := ((79838667755 : Rat) / 68719476736)
def q11EdgeS002G039082P05LogUp : Rat := ((1277418684081 : Rat) / 1099511627776)
def q11EdgeS002G039082P05LogY : Rat := ((11119191019 : Rat) / 148558144491)
theorem q11EdgeS002G039082P05LogK_exact : logRed q11EdgeS002G039082P05LogArgument = q11EdgeS002G039082P05LogK := by
  have hBridge1 : q11EdgeS002G039082P05LogArgument = N3.frac (923061134796969666404063147223950542449209) (397252859812207798741164849483943506250000) := rfl
  have hInt2 : (397252859812207798741164849483943506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26759940275391727462199765315960131555689 : Int) * 923061134796969666404063147223950542449209 + (-62179692927519973873079367614926694525510 : Int) * 397252859812207798741164849483943506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P05LogArgument.num = (923061134796969666404063147223950542449209 : Int) ∧ q11EdgeS002G039082P05LogArgument.den = (397252859812207798741164849483943506250000 : Nat) := N3.canonical hInt2 (26759940275391727462199765315960131555689) (-62179692927519973873079367614926694525510) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 923061134796969666404063147223950542449209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (923061134796969666404063147223950542449209 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 923061134796969666404063147223950542449209 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397252859812207798741164849483943506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397252859812207798741164849483943506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397252859812207798741164849483943506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (794505719624415597482329698967887012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (923061134796969666404063147223950542449209 : Int) * 1 * (794505719624415597482329698967887012500000 : Int) = (923061134796969666404063147223950542449209 : Int) * 397252859812207798741164849483943506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P05LogArgument / pow2z (1 : Int)) = N3.frac (923061134796969666404063147223950542449209) (794505719624415597482329698967887012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (794505719624415597482329698967887012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794505719624415597482329698967887012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (923061134796969666404063147223950542449209 : Int) * 3 ≤ (4 : Int) * 794505719624415597482329698967887012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408839474106753390717129354199696422652373 rfl
  have hBridge42 : (q11EdgeS002G039082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (794505719624415597482329698967887012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794505719624415597482329698967887012499999 rfl
  have hInt45 : (2 : Int) * 794505719624415597482329698967887012500000 ≤ (923061134796969666404063147223950542449209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1180171965142077804247530043736077602347627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 923061134796969666404063147223950542449209 : Int) - (Nat.log2 397252859812207798741164849483943506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G039082P05LogDown_exact : rdn (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK) = q11EdgeS002G039082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogArgument = N3.frac (923061134796969666404063147223950542449209) (397252859812207798741164849483943506250000) := rfl
  have hInt10 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794505719624415597482329698967887012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (923061134796969666404063147223950542449209 : Int) * 1 * (794505719624415597482329698967887012500000 : Int) = (923061134796969666404063147223950542449209 : Int) * 397252859812207798741164849483943506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK) = N3.frac (923061134796969666404063147223950542449209) (794505719624415597482329698967887012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794505719624415597482329698967887012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277418684080 : Int) * 794505719624415597482329698967887012500000 ≤ (923061134796969666404063147223950542449209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 723468805122606436238634855775462393629184 rfl
  have hInt18 : (923061134796969666404063147223950542449209 : Int) * 1099511627776 < ((1277418684080 : Int)+1) * 794505719624415597482329698967887012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71036914501809161243694843192424618870815 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK)) = N3.frac (1277418684080) 1099511627776 := root129_rdn_cert (1277418684080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P05LogDown = N3.frac (79838667755) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277418684080 : Int) * 68719476736 = (79838667755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK)) = q11EdgeS002G039082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P05LogUp_exact : rup (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK) = q11EdgeS002G039082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogArgument = N3.frac (923061134796969666404063147223950542449209) (397252859812207798741164849483943506250000) := rfl
  have hInt10 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794505719624415597482329698967887012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (923061134796969666404063147223950542449209 : Int) * 1 * (794505719624415597482329698967887012500000 : Int) = (923061134796969666404063147223950542449209 : Int) * 397252859812207798741164849483943506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK) = N3.frac (923061134796969666404063147223950542449209) (794505719624415597482329698967887012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794505719624415597482329698967887012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277418684081 : Int)-1) * 794505719624415597482329698967887012500000 < (923061134796969666404063147223950542449209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723468805122606436238634855775462393629183 rfl
  have hInt18 : (923061134796969666404063147223950542449209 : Int) * 1099511627776 ≤ (1277418684081 : Int) * 794505719624415597482329698967887012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71036914501809161243694843192424618870816 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK)) = N3.frac (1277418684081) 1099511627776 := root129_rup_cert (1277418684081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P05LogUp = N3.frac (1277418684081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277418684081 : Int) * 1099511627776 = (1277418684081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P05LogArgument / pow2z q11EdgeS002G039082P05LogK)) = q11EdgeS002G039082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P05LogY_exact : logCoordinate q11EdgeS002G039082P05LogDown = q11EdgeS002G039082P05LogY := by
  have hBridge1 : q11EdgeS002G039082P05LogDown = N3.frac (79838667755) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79838667755 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (11119191019 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P05LogDown - (1 : Rat)) = N3.frac (11119191019) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79838667755 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148558144491 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P05LogDown + (1 : Rat)) = N3.frac (148558144491) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11119191019 : Int) * 68719476736 * (148558144491 : Int) = (11119191019 : Int) * 68719476736 * (148558144491 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P05LogDown - (1 : Rat)) / (q11EdgeS002G039082P05LogDown + (1 : Rat))) = N3.frac (11119191019) (148558144491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P05LogDown = ((q11EdgeS002G039082P05LogDown - (1 : Rat)) / (q11EdgeS002G039082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P05LogDown = N3.frac (11119191019) (148558144491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt23 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11119191019 : Int) * 148558144491 = (11119191019 : Int) * 148558144491 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P05LogDown = q11EdgeS002G039082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P05LogH0 : Rat := ((2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332 : Rat) / 2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385)
def q11EdgeS002G039082P05LogH1 : Rat := ((30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227 : Rat) / 91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585)
def q11EdgeS002G039082P05LogH2 : Rat := ((831019992128085912401039827792076179697507325114945980286030344911712 : Rat) / 4138467297911530206591842131035889809383732200936919069754189367399785)
def q11EdgeS002G039082P05LogH3 : Rat := ((5381153617965034595989993910584623209339395591 : Rat) / 37503913702042199567527039562962859041415131197)
def q11EdgeS002G039082P05LogH4 : Rat := ((27097496991216695829460 : Rat) / 242764745240697170139891)
def q11EdgeS002G039082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P05LogP1 : Rat := ((123636408917010258361 : Rat) / 22069522294608833649081)
def q11EdgeS002G039082P05LogP2 : Rat := ((15285961609894173726719828515307970406321 : Rat) / 487063814312236358019831682635881286252144561)
def q11EdgeS002G039082P05LogP3 : Rat := ((1889901400290596504884996963016618630692005920750962357499881 : Rat) / 10749265708861117419719070470223090413983720002433556025335556798441)
def q11EdgeS002G039082P05LogP4 : Rat := ((233660622339158479398631059021678235453207978823864042029678829857799521836755041 : Rat) / 237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721)
def q11EdgeS002G039082P05LogP5 : Rat := ((28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801 : Rat) / 5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401)
def q11EdgeS002G039082P05LogP6 : Rat := ((3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161 : Rat) / 115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481)
theorem q11EdgeS002G039082P05LogH6_exact : hsum (q11EdgeS002G039082P05LogY ^ 2) 6 0 = q11EdgeS002G039082P05LogH6 := by
  have hBridge1 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt2 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge6 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge8 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P05LogH5_exact : hsum (q11EdgeS002G039082P05LogY ^ 2) 5 1 = q11EdgeS002G039082P05LogH5 := by
  have hBridge1 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt2 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge6 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge8 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123636408917010258361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22069522294608833649081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH6)) = q11EdgeS002G039082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 5 0 q11EdgeS002G039082P05LogH6 q11EdgeS002G039082P05LogH5 q11EdgeS002G039082P05LogH6_exact hBridge32
theorem q11EdgeS002G039082P05LogH4_exact : hsum (q11EdgeS002G039082P05LogY ^ 2) 4 2 = q11EdgeS002G039082P05LogH4 := by
  have hBridge1 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt2 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge6 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge8 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogH4 = N3.frac (27097496991216695829460) (242764745240697170139891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242764745240697170139891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123636408917010258361 : Int) * (1 : Int) * (242764745240697170139891 : Int) = (123636408917010258361 : Int) * 22069522294608833649081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH5) = N3.frac (123636408917010258361) (242764745240697170139891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242764745240697170139891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242764745240697170139891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242764745240697170139891 + (123636408917010258361 : Int) * 9) * (242764745240697170139891 : Int) = (27097496991216695829460 : Int) * 9 * 242764745240697170139891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH5)) = N3.frac (27097496991216695829460) (242764745240697170139891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242764745240697170139891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242764745240697170139891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27097496991216695829460 : Int) * 242764745240697170139891 = (27097496991216695829460 : Int) * 242764745240697170139891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH5)) = q11EdgeS002G039082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 4 1 q11EdgeS002G039082P05LogH5 q11EdgeS002G039082P05LogH4 q11EdgeS002G039082P05LogH5_exact hBridge32
theorem q11EdgeS002G039082P05LogH3_exact : hsum (q11EdgeS002G039082P05LogY ^ 2) 3 3 = q11EdgeS002G039082P05LogH3 := by
  have hBridge1 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt2 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge6 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge8 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogH3 = N3.frac (5381153617965034595989993910584623209339395591) (37503913702042199567527039562962859041415131197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P05LogH4 = N3.frac (27097496991216695829460) (242764745240697170139891) := rfl
  have hInt19 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242764745240697170139891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5357701957434599938218148508994694148773590171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123636408917010258361 : Int) * (27097496991216695829460 : Int) * (5357701957434599938218148508994694148773590171 : Int) = (3350237218633522538835057369989865795115060 : Int) * 22069522294608833649081 * 242764745240697170139891 := rfl
  have hBridge23 : ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH4) = N3.frac (3350237218633522538835057369989865795115060) (5357701957434599938218148508994694148773590171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5357701957434599938218148508994694148773590171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37503913702042199567527039562962859041415131197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5357701957434599938218148508994694148773590171 + (3350237218633522538835057369989865795115060 : Int) * 7) * (37503913702042199567527039562962859041415131197 : Int) = (5381153617965034595989993910584623209339395591 : Int) * 7 * 5357701957434599938218148508994694148773590171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH4)) = N3.frac (5381153617965034595989993910584623209339395591) (37503913702042199567527039562962859041415131197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37503913702042199567527039562962859041415131197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37503913702042199567527039562962859041415131197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5381153617965034595989993910584623209339395591 : Int) * 37503913702042199567527039562962859041415131197 = (5381153617965034595989993910584623209339395591 : Int) * 37503913702042199567527039562962859041415131197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH4)) = q11EdgeS002G039082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 3 2 q11EdgeS002G039082P05LogH4 q11EdgeS002G039082P05LogH3 q11EdgeS002G039082P05LogH4_exact hBridge32
theorem q11EdgeS002G039082P05LogH2_exact : hsum (q11EdgeS002G039082P05LogY ^ 2) 2 4 = q11EdgeS002G039082P05LogH2 := by
  have hBridge1 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt2 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge6 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge8 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogH2 = N3.frac (831019992128085912401039827792076179697507325114945980286030344911712) (4138467297911530206591842131035889809383732200936919069754189367399785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P05LogH3 = N3.frac (5381153617965034595989993910584623209339395591) (37503913702042199567527039562962859041415131197) := rfl
  have hInt19 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37503913702042199567527039562962859041415131197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (827693459582306041318368426207177961876746440187383813950837873479957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123636408917010258361 : Int) * (5381153617965034595989993910584623209339395591 : Int) * (827693459582306041318368426207177961876746440187383813950837873479957 : Int) = (665306509155974216534280316979643564152176985512433267038494286351 : Int) * 22069522294608833649081 * 37503913702042199567527039562962859041415131197 := rfl
  have hBridge23 : ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH3) = N3.frac (665306509155974216534280316979643564152176985512433267038494286351) (827693459582306041318368426207177961876746440187383813950837873479957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (827693459582306041318368426207177961876746440187383813950837873479957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4138467297911530206591842131035889809383732200936919069754189367399785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 827693459582306041318368426207177961876746440187383813950837873479957 + (665306509155974216534280316979643564152176985512433267038494286351 : Int) * 5) * (4138467297911530206591842131035889809383732200936919069754189367399785 : Int) = (831019992128085912401039827792076179697507325114945980286030344911712 : Int) * 5 * 827693459582306041318368426207177961876746440187383813950837873479957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH3)) = N3.frac (831019992128085912401039827792076179697507325114945980286030344911712) (4138467297911530206591842131035889809383732200936919069754189367399785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4138467297911530206591842131035889809383732200936919069754189367399785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4138467297911530206591842131035889809383732200936919069754189367399785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (831019992128085912401039827792076179697507325114945980286030344911712 : Int) * 4138467297911530206591842131035889809383732200936919069754189367399785 = (831019992128085912401039827792076179697507325114945980286030344911712 : Int) * 4138467297911530206591842131035889809383732200936919069754189367399785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH3)) = q11EdgeS002G039082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 2 3 q11EdgeS002G039082P05LogH3 q11EdgeS002G039082P05LogH2 q11EdgeS002G039082P05LogH3_exact hBridge32
theorem q11EdgeS002G039082P05LogH1_exact : hsum (q11EdgeS002G039082P05LogY ^ 2) 1 5 = q11EdgeS002G039082P05LogH1 := by
  have hBridge1 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt2 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge6 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge8 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogH1 = N3.frac (30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227) (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P05LogH2 = N3.frac (831019992128085912401039827792076179697507325114945980286030344911712) (4138467297911530206591842131035889809383732200936919069754189367399785) := rfl
  have hInt19 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4138467297911530206591842131035889809383732200936919069754189367399785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123636408917010258361 : Int) * (831019992128085912401039827792076179697507325114945980286030344911712 : Int) * (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) = (102744327564958675809199468508432816048825057963905163147950241828536248077070962854824032 : Int) * 22069522294608833649081 * 4138467297911530206591842131035889809383732200936919069754189367399785 := rfl
  have hBridge23 : ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH2) = N3.frac (102744327564958675809199468508432816048825057963905163147950241828536248077070962854824032) (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 + (102744327564958675809199468508432816048825057963905163147950241828536248077070962854824032 : Int) * 3) * (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) = (30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227 : Int) * 3 * 91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH2)) = N3.frac (30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227) (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227 : Int) * 91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 = (30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227 : Int) * 91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH2)) = q11EdgeS002G039082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 1 4 q11EdgeS002G039082P05LogH2 q11EdgeS002G039082P05LogH1 q11EdgeS002G039082P05LogH2_exact hBridge32
theorem q11EdgeS002G039082P05LogH0_exact : hsum (q11EdgeS002G039082P05LogY ^ 2) 0 6 = q11EdgeS002G039082P05LogH0 := by
  have hBridge1 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt2 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge6 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge8 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P05LogH0 = N3.frac (2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332) (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P05LogH1 = N3.frac (30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227) (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585) := rfl
  have hInt19 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123636408917010258361 : Int) * (30547409759820989902683515646978068985157539846205885926250994011181646567593034990229773227 : Int) * (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) = (3776772044420698030684838343174747434752228649681964853035837464802328427469477493860202122735566073645710700947 : Int) * 22069522294608833649081 * 91333996296768093680622948535408908507326144364725942289309131308059330958547892082124847585 := rfl
  have hBridge23 : ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH1) = N3.frac (3776772044420698030684838343174747434752228649681964853035837464802328427469477493860202122735566073645710700947) (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 + (3776772044420698030684838343174747434752228649681964853035837464802328427469477493860202122735566073645710700947 : Int) * 1) * (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) = (2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332 : Int) * 1 * 2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH1)) = N3.frac (2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332) (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332 : Int) * 2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 = (2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332 : Int) * 2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P05LogY ^ 2) * q11EdgeS002G039082P05LogH1)) = q11EdgeS002G039082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 0 5 q11EdgeS002G039082P05LogH1 q11EdgeS002G039082P05LogH0 q11EdgeS002G039082P05LogH1_exact hBridge32
theorem q11EdgeS002G039082P05LogP0_exact : (q11EdgeS002G039082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P05LogP0 := by
  have hBridge1 : q11EdgeS002G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P05LogP1_exact : (q11EdgeS002G039082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P05LogP1 := by
  have hBridge1 : q11EdgeS002G039082P05LogP1 = N3.frac (123636408917010258361) (22069522294608833649081) := rfl
  have hBridge2 : q11EdgeS002G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt4 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge8 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge10 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123636408917010258361 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 1 * 22069522294608833649081 := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogP0 * (q11EdgeS002G039082P05LogY ^ 2)) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123636408917010258361 : Int) * 22069522294608833649081 = (123636408917010258361 : Int) * 22069522294608833649081 := rfl
  have hBridge19 : (q11EdgeS002G039082P05LogP0 * (q11EdgeS002G039082P05LogY ^ 2)) = q11EdgeS002G039082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 0 q11EdgeS002G039082P05LogP0 q11EdgeS002G039082P05LogP1 q11EdgeS002G039082P05LogP0_exact hBridge19
theorem q11EdgeS002G039082P05LogP2_exact : (q11EdgeS002G039082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P05LogP2 := by
  have hBridge1 : q11EdgeS002G039082P05LogP2 = N3.frac (15285961609894173726719828515307970406321) (487063814312236358019831682635881286252144561) := rfl
  have hBridge2 : q11EdgeS002G039082P05LogP1 = N3.frac (123636408917010258361) (22069522294608833649081) := rfl
  have hBridge3 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt4 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge8 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge10 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge9.trans hBridge8
  have hInt11 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (487063814312236358019831682635881286252144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123636408917010258361 : Int) * (123636408917010258361 : Int) * (487063814312236358019831682635881286252144561 : Int) = (15285961609894173726719828515307970406321 : Int) * 22069522294608833649081 * 22069522294608833649081 := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogP1 * (q11EdgeS002G039082P05LogY ^ 2)) = N3.frac (15285961609894173726719828515307970406321) (487063814312236358019831682635881286252144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (487063814312236358019831682635881286252144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487063814312236358019831682635881286252144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15285961609894173726719828515307970406321 : Int) * 487063814312236358019831682635881286252144561 = (15285961609894173726719828515307970406321 : Int) * 487063814312236358019831682635881286252144561 := rfl
  have hBridge19 : (q11EdgeS002G039082P05LogP1 * (q11EdgeS002G039082P05LogY ^ 2)) = q11EdgeS002G039082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 1 q11EdgeS002G039082P05LogP1 q11EdgeS002G039082P05LogP2 q11EdgeS002G039082P05LogP1_exact hBridge19
theorem q11EdgeS002G039082P05LogP3_exact : (q11EdgeS002G039082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P05LogP3 := by
  have hBridge1 : q11EdgeS002G039082P05LogP3 = N3.frac (1889901400290596504884996963016618630692005920750962357499881) (10749265708861117419719070470223090413983720002433556025335556798441) := rfl
  have hBridge2 : q11EdgeS002G039082P05LogP2 = N3.frac (15285961609894173726719828515307970406321) (487063814312236358019831682635881286252144561) := rfl
  have hBridge3 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt4 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge8 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge10 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge9.trans hBridge8
  have hInt11 : (487063814312236358019831682635881286252144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10749265708861117419719070470223090413983720002433556025335556798441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15285961609894173726719828515307970406321 : Int) * (123636408917010258361 : Int) * (10749265708861117419719070470223090413983720002433556025335556798441 : Int) = (1889901400290596504884996963016618630692005920750962357499881 : Int) * 487063814312236358019831682635881286252144561 * 22069522294608833649081 := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogP2 * (q11EdgeS002G039082P05LogY ^ 2)) = N3.frac (1889901400290596504884996963016618630692005920750962357499881) (10749265708861117419719070470223090413983720002433556025335556798441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10749265708861117419719070470223090413983720002433556025335556798441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10749265708861117419719070470223090413983720002433556025335556798441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1889901400290596504884996963016618630692005920750962357499881 : Int) * 10749265708861117419719070470223090413983720002433556025335556798441 = (1889901400290596504884996963016618630692005920750962357499881 : Int) * 10749265708861117419719070470223090413983720002433556025335556798441 := rfl
  have hBridge19 : (q11EdgeS002G039082P05LogP2 * (q11EdgeS002G039082P05LogY ^ 2)) = q11EdgeS002G039082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 2 q11EdgeS002G039082P05LogP2 q11EdgeS002G039082P05LogP3 q11EdgeS002G039082P05LogP2_exact hBridge19
theorem q11EdgeS002G039082P05LogP4_exact : (q11EdgeS002G039082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P05LogP4 := by
  have hBridge1 : q11EdgeS002G039082P05LogP4 = N3.frac (233660622339158479398631059021678235453207978823864042029678829857799521836755041) (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721) := rfl
  have hBridge2 : q11EdgeS002G039082P05LogP3 = N3.frac (1889901400290596504884996963016618630692005920750962357499881) (10749265708861117419719070470223090413983720002433556025335556798441) := rfl
  have hBridge3 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt4 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge8 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge10 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge9.trans hBridge8
  have hInt11 : (10749265708861117419719070470223090413983720002433556025335556798441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1889901400290596504884996963016618630692005920750962357499881 : Int) * (123636408917010258361 : Int) * (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 : Int) = (233660622339158479398631059021678235453207978823864042029678829857799521836755041 : Int) * 10749265708861117419719070470223090413983720002433556025335556798441 * 22069522294608833649081 := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogP3 * (q11EdgeS002G039082P05LogY ^ 2)) = N3.frac (233660622339158479398631059021678235453207978823864042029678829857799521836755041) (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233660622339158479398631059021678235453207978823864042029678829857799521836755041 : Int) * 237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 = (233660622339158479398631059021678235453207978823864042029678829857799521836755041 : Int) * 237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 := rfl
  have hBridge19 : (q11EdgeS002G039082P05LogP3 * (q11EdgeS002G039082P05LogY ^ 2)) = q11EdgeS002G039082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 3 q11EdgeS002G039082P05LogP3 q11EdgeS002G039082P05LogP4 q11EdgeS002G039082P05LogP3_exact hBridge19
theorem q11EdgeS002G039082P05LogP5_exact : (q11EdgeS002G039082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P05LogP5 := by
  have hBridge1 : q11EdgeS002G039082P05LogP5 = N3.frac (28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801) (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401) := rfl
  have hBridge2 : q11EdgeS002G039082P05LogP4 = N3.frac (233660622339158479398631059021678235453207978823864042029678829857799521836755041) (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721) := rfl
  have hBridge3 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt4 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge8 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge10 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge9.trans hBridge8
  have hInt11 : (237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233660622339158479398631059021678235453207978823864042029678829857799521836755041 : Int) * (123636408917010258361 : Int) * (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 : Int) = (28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801 : Int) * 237231159212384658910708957234828333785262712635651798154049691709245015476747771641882721 * 22069522294608833649081 := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogP4 * (q11EdgeS002G039082P05LogY ^ 2)) = N3.frac (28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801) (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801 : Int) * 5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 = (28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801 : Int) * 5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 := rfl
  have hBridge19 : (q11EdgeS002G039082P05LogP4 * (q11EdgeS002G039082P05LogY ^ 2)) = q11EdgeS002G039082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 4 q11EdgeS002G039082P05LogP4 q11EdgeS002G039082P05LogP5 q11EdgeS002G039082P05LogP4_exact hBridge19
theorem q11EdgeS002G039082P05LogP6_exact : (q11EdgeS002G039082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P05LogP6 := by
  have hBridge1 : q11EdgeS002G039082P05LogP6 = N3.frac (3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161) (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481) := rfl
  have hBridge2 : q11EdgeS002G039082P05LogP5 = N3.frac (28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801) (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401) := rfl
  have hBridge3 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hInt4 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge8 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge10 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge9.trans hBridge8
  have hInt11 : (5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28888960251327299795612509615338854506401085171479453424448702011235030261766856055597729413279147801 : Int) * (123636408917010258361 : Int) * (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 : Int) = (3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161 : Int) * 5235578357213621023072468928811966962718761755042525433376196289048039168553602699701570361957844721759471429401 * 22069522294608833649081 := rfl
  have hBridge15 : (q11EdgeS002G039082P05LogP5 * (q11EdgeS002G039082P05LogY ^ 2)) = N3.frac (3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161) (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161 : Int) * 115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 = (3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161 : Int) * 115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 := rfl
  have hBridge19 : (q11EdgeS002G039082P05LogP5 * (q11EdgeS002G039082P05LogY ^ 2)) = q11EdgeS002G039082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05LogY ^ 2) 5 q11EdgeS002G039082P05LogP5 q11EdgeS002G039082P05LogP6 q11EdgeS002G039082P05LogP5_exact hBridge19
def q11EdgeS002G039082P05LogPositive : QI := ⟨((463511475731 : Rat) / 549755813888), ((115877868933 : Rat) / 137438953472)⟩
theorem q11EdgeS002G039082P05LogPositive_exact : logPos q11EdgeS002G039082P05LogArgument q11EdgeS002G039082P05LogK = q11EdgeS002G039082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P05LogArgument q11EdgeS002G039082P05LogK q11EdgeS002G039082P05LogDown q11EdgeS002G039082P05LogUp q11EdgeS002G039082P05LogY q11EdgeS002G039082P05LogH0 q11EdgeS002G039082P05LogP6 q11EdgeS002G039082P05LogPositive
    q11EdgeS002G039082P05LogDown_exact q11EdgeS002G039082P05LogUp_exact q11EdgeS002G039082P05LogY_exact q11EdgeS002G039082P05LogH0_exact q11EdgeS002G039082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P05LogDown = N3.frac (79838667755) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G039082P05LogUp = N3.frac (1277418684081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082P05LogY = N3.frac (11119191019) (148558144491) := rfl
  have hBridge7 : q11EdgeS002G039082P05LogH0 = N3.frac (2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332) (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385) := rfl
  have hBridge8 : q11EdgeS002G039082P05LogP6 = N3.frac (3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161) (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79838667755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79838667754 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148558144491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148558144490 rfl
  have hInt15 : (0 : Int) * 148558144491 ≤ (11119191019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11119191019 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G039082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11119191019 : Int) * (2019474439571664791913585375935782028081475504341054256702871408748297408320606516878964791476505783951042211020332 : Int) * (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 : Int) = (22454922051585313361124042336194886247385148228137546004122288319665946574139463855113457219402770862409982888467178400798308 : Int) * 148558144491 * 2015697667527244093882900537592607280646723275691372291849835571283495079893137039385104589353770217877396500319385 := rfl
  have hBridge21 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0) = N3.frac (22454922051585313361124042336194886247385148228137546004122288319665946574139463855113457219402770862409982888467178400798308) (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (22454922051585313361124042336194886247385148228137546004122288319665946574139463855113457219402770862409982888467178400798308 : Int) * (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 : Int) = (44909844103170626722248084672389772494770296456275092008244576639331893148278927710226914438805541724819965776934356801596616 : Int) * 1 * 299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) = N3.frac (44909844103170626722248084672389772494770296456275092008244576639331893148278927710226914438805541724819965776934356801596616) (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17165405326865449874906603645481998175943284689364372863251382261372557756682584096382159237310236325407886905941309049413400086360686985702230171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11119191019 : Int) * (3571727302820357482918971527453087610611522877380431908591276470288245210649889241203629689504152564972819077208915014161 : Int) * (17165405326865449874906603645481998175943284689364372863251382261372557756682584096382159237310236325407886905941309049413400086360686985702230171 : Int) = (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059 : Int) * 148558144491 * 115546713279697501165436817608952631569949760468998861974022380302001949003883806837780701406446703688237754202264210679029973900030481 := rfl
  have hBridge31 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) = N3.frac (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059) (17165405326865449874906603645481998175943284689364372863251382261372557756682584096382159237310236325407886905941309049413400086360686985702230171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148558144491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11119191019 : Int) * (11119191019 : Int) * (22069522294608833649081 : Int) = (123636408917010258361 : Int) * 148558144491 * 148558144491 := rfl
  have hBridge36 : (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) = N3.frac (123636408917010258361) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G039082P05LogY ^ 2) = (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogY) := pow_two q11EdgeS002G039082P05LogY
  have hBridge38 : (q11EdgeS002G039082P05LogY ^ 2) = N3.frac (123636408917010258361) (22069522294608833649081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 22069522294608833649081 - (123636408917010258361 : Int) * 1) * (22069522294608833649081 : Int) = (21945885885691823390720 : Int) * 1 * 22069522294608833649081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2)) = N3.frac (21945885885691823390720) (22069522294608833649081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17165405326865449874906603645481998175943284689364372863251382261372557756682584096382159237310236325407886905941309049413400086360686985702230171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22069522294608833649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17069242435621673699516608769379629243801805253636153974090602541453467524007752939733998750059504930568096495438163052273865685690043573228011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21945885885691823390720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059 : Int) * 22069522294608833649081 * (17069242435621673699516608769379629243801805253636153974090602541453467524007752939733998750059504930568096495438163052273865685690043573228011520 : Int) = (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059 : Int) * 17165405326865449874906603645481998175943284689364372863251382261372557756682584096382159237310236325407886905941309049413400086360686985702230171 * (21945885885691823390720 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))) = N3.frac (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059) (17069242435621673699516608769379629243801805253636153974090602541453467524007752939733998750059504930568096495438163052273865685690043573228011520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17069242435621673699516608769379629243801805253636153974090602541453467524007752939733998750059504930568096495438163052273865685690043573228011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059 : Int) * (8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 : Int) = (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059 : Int) * 1 * 17069242435621673699516608769379629243801805253636153974090602541453467524007752939733998750059504930568096495438163052273865685690043573228011520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2)))) = N3.frac (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059) (8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G039082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G039082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G039082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277418684081 : Int) * 68719476736 - (79838667755 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G039082P05LogUp - q11EdgeS002G039082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277418684080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79838667755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1277418684080 : Int) = (1 : Int) * 1099511627776 * (79838667755 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G039082P05LogUp - q11EdgeS002G039082P05LogDown) / q11EdgeS002G039082P05LogDown) = N3.frac (1) (1277418684080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (258624885388207177265403163172418624906087958388426575365009129415961629151632620298999981061507650463152977203608531095058570995303690503454720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((44909844103170626722248084672389772494770296456275092008244576639331893148278927710226914438805541724819965776934356801596616 : Int) * 8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 - (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059 : Int) * 299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035) * (258624885388207177265403163172418624906087958388426575365009129415961629151632620298999981061507650463152977203608531095058570995303690503454720 : Int) = (38787340174433759977236376336415188768726965872308641001406462404087387565254159374387559175976583988614232190379383458854464708234578370289349 : Int) * 299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 * 8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) = N3.frac (38787340174433759977236376336415188768726965872308641001406462404087387565254159374387559175976583988614232190379383458854464708234578370289349) (258624885388207177265403163172418624906087958388426575365009129415961629151632620298999981061507650463152977203608531095058570995303690503454720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G039082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (258624885388207177265403163172418624906087958388426575365009129415961629151632620298999981061507650463152977203608531095058570995303690503454720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24664391077824323393383327786676275721176906432001740967274582807155764498866331128978727441931500479045198173867085561281067943125123072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38787340174433759977236376336415188768726965872308641001406462404087387565254159374387559175976583988614232190379383458854464708234578370289349 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 258624885388207177265403163172418624906087958388426575365009129415961629151632620298999981061507650463152977203608531095058570995303690503454720) * (24664391077824323393383327786676275721176906432001740967274582807155764498866331128978727441931500479045198173867085561281067943125123072000000000000000000000 : Int) = (20795102148428779757132198380397162869805344133805937841372046522861666153503850313621567502293399611161942834355144480611415050642257887082572465756278772149 : Int) * 258624885388207177265403163172418624906087958388426575365009129415961629151632620298999981061507650463152977203608531095058570995303690503454720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) + ((q11EdgeS002G039082P05LogK : Rat) * L2.lo)) = N3.frac (20795102148428779757132198380397162869805344133805937841372046522861666153503850313621567502293399611161942834355144480611415050642257887082572465756278772149) (24664391077824323393383327786676275721176906432001740967274582807155764498866331128978727441931500479045198173867085561281067943125123072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1706924243562167369951660876937962924380180525363615397409060254145346752400775293973399875005950493056809649543816305227386568569004357322801152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((44909844103170626722248084672389772494770296456275092008244576639331893148278927710226914438805541724819965776934356801596616 : Int) * 8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 + (39714718147837212294442074112773083703731814276081536724349150270175076487528011604136123993736331763651583862413235412193249020059 : Int) * 299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035) * (1706924243562167369951660876937962924380180525363615397409060254145346752400775293973399875005950493056809649543816305227386568569004357322801152 : Int) = (255996445151278701737019218705258022703243083990718523334993084481666497590785521901552901766087108774451426989209391461984432368513094543517727 : Int) * 299448305342684006778082307297864129691734504315851712854701694473324992402252241136236325378364616343042820617344924478258035 * 8534621217810836849758304384689814621900902626818076987045301270726733762003876469866999375029752465284048247719081526136932842845021786614005760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) = N3.frac (255996445151278701737019218705258022703243083990718523334993084481666497590785521901552901766087108774451426989209391461984432368513094543517727) (1706924243562167369951660876937962924380180525363615397409060254145346752400775293973399875005950493056809649543816305227386568569004357322801152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1706924243562167369951660876937962924380180525363615397409060254145346752400775293973399875005950493056809649543816305227386568569004357322801152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277418684080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775874656164621531796209489517255874718263875165279726095027388247884887454897860896999943184522951389458931610825593285175712985911071510364160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((255996445151278701737019218705258022703243083990718523334993084481666497590785521901552901766087108774451426989209391461984432368513094543517727 : Int) * 1277418684080 + (1 : Int) * 1706924243562167369951660876937962924380180525363615397409060254145346752400775293973399875005950493056809649543816305227386568569004357322801152) * (775874656164621531796209489517255874718263875165279726095027388247884887454897860896999943184522951389458931610825593285175712985911071510364160 : Int) = (116362020523915877733256409863416742711363408221366744258551215005761761751466247753006748430829602405401081147707671930974784951914787070370737 : Int) * 1706924243562167369951660876937962924380180525363615397409060254145346752400775293973399875005950493056809649543816305227386568569004357322801152 * 1277418684080 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) + ((q11EdgeS002G039082P05LogUp - q11EdgeS002G039082P05LogDown) / q11EdgeS002G039082P05LogDown)) = N3.frac (116362020523915877733256409863416742711363408221366744258551215005761761751466247753006748430829602405401081147707671930974784951914787070370737) (775874656164621531796209489517255874718263875165279726095027388247884887454897860896999943184522951389458931610825593285175712985911071510364160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G039082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (775874656164621531796209489517255874718263875165279726095027388247884887454897860896999943184522951389458931610825593285175712985911071510364160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (73993173233472970180149983360028827163530719296005222901823748421467293496598993386936182325794501437135594521601256683843203829375369216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((116362020523915877733256409863416742711363408221366744258551215005761761751466247753006748430829602405401081147707671930974784951914787070370737 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 775874656164621531796209489517255874718263875165279726095027388247884887454897860896999943184522951389458931610825593285175712985911071510364160) * (73993173233472970180149983360028827163530719296005222901823748421467293496598993386936182325794501437135594521601256683843203829375369216000000000000000000000 : Int) = (62385306445344951885296127031138979104809663391823666521805395442137786125096549740960447192087064935747885284810776126179571552571255086798928345544012466913 : Int) * 775874656164621531796209489517255874718263875165279726095027388247884887454897860896999943184522951389458931610825593285175712985911071510364160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) + ((q11EdgeS002G039082P05LogUp - q11EdgeS002G039082P05LogDown) / q11EdgeS002G039082P05LogDown)) + ((q11EdgeS002G039082P05LogK : Rat) * L2.hi)) = N3.frac (62385306445344951885296127031138979104809663391823666521805395442137786125096549740960447192087064935747885284810776126179571552571255086798928345544012466913) (73993173233472970180149983360028827163530719296005222901823748421467293496598993386936182325794501437135594521601256683843203829375369216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24664391077824323393383327786676275721176906432001740967274582807155764498866331128978727441931500479045198173867085561281067943125123072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (927022951462 : Int) * 24664391077824323393383327786676275721176906432001740967274582807155764498866331128978727441931500479045198173867085561281067943125123072000000000000000000000 ≤ (20795102148428779757132198380397162869805344133805937841372046522861666153503850313621567502293399611161942834355144480611415050642257887082572465756278772149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9398781902437580103798358172353111995953945855972041511773370804437508008231279075085627494766729707525748041858559679209301510701324281164091657981603610624 rfl
  have hInt114 : (20795102148428779757132198380397162869805344133805937841372046522861666153503850313621567502293399611161942834355144480611415050642257887082572465756278772149 : Int) * 1099511627776 < ((927022951462 : Int)+1) * 24664391077824323393383327786676275721176906432001740967274582807155764498866331128978727441931500479045198173867085561281067943125123072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15265609175386743289584969614323163725222960576029699455501212002718256490635052053893099947164770771519450132008525882071766432423798790835908342018396389375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) + ((q11EdgeS002G039082P05LogK : Rat) * L2.lo))) = N3.frac (927022951462) 1099511627776 := root129_rdn_cert (927022951462 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (73993173233472970180149983360028827163530719296005222901823748421467293496598993386936182325794501437135594521601256683843203829375369216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((927022951464 : Int)-1) * 73993173233472970180149983360028827163530719296005222901823748421467293496598993386936182325794501437135594521601256683843203829375369216000000000000000000000 < (62385306445344951885296127031138979104809663391823666521805395442137786125096549740960447192087064935747885284810776126179571552571255086798928345544012466913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18648422990720281371832056913570348948549586638993793789690757342190768732373907321022755548336215504003346775437606024425608381937511413483743745949971775487 rfl
  have hInt118 : (62385306445344951885296127031138979104809663391823666521805395442137786125096549740960447192087064935747885284810776126179571552571255086798928345544012466913 : Int) * 1099511627776 ≤ (927022951464 : Int) * 73993173233472970180149983360028827163530719296005222901823748421467293496598993386936182325794501437135594521601256683843203829375369216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55344750242752688808317926446458478214981132657011429112132991079276524764225086065913426777458285933132247746163650659417595447437857802516256254050028224512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) + ((q11EdgeS002G039082P05LogUp - q11EdgeS002G039082P05LogDown) / q11EdgeS002G039082P05LogDown)) + ((q11EdgeS002G039082P05LogK : Rat) * L2.hi))) = N3.frac (927022951464) 1099511627776 := root129_rup_cert (927022951464 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G039082P05LogPositive.lo = N3.frac (463511475731) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G039082P05LogPositive.hi = N3.frac (115877868933) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (927022951462 : Int) * 549755813888 = (463511475731 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) + ((q11EdgeS002G039082P05LogK : Rat) * L2.lo))) = q11EdgeS002G039082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (927022951464 : Int) * 137438953472 = (115877868933 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P05LogY * q11EdgeS002G039082P05LogP6) / ((1 : Rat) - (q11EdgeS002G039082P05LogY ^ 2))))) + ((q11EdgeS002G039082P05LogUp - q11EdgeS002G039082P05LogDown) / q11EdgeS002G039082P05LogDown)) + ((q11EdgeS002G039082P05LogK : Rat) * L2.hi))) = q11EdgeS002G039082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G039082P05LogValue : QI := ⟨((463511475731 : Rat) / 549755813888), ((115877868933 : Rat) / 137438953472)⟩
theorem q11EdgeS002G039082P05LogValue_exact : logI q11EdgeS002G039082P05LogArgument = q11EdgeS002G039082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P05LogArgument q11EdgeS002G039082P05LogK q11EdgeS002G039082P05LogPositive q11EdgeS002G039082P05LogValue q11EdgeS002G039082P05LogK_exact q11EdgeS002G039082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P05LogArgument = N3.frac (923061134796969666404063147223950542449209) (397252859812207798741164849483943506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397252859812207798741164849483943506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397252859812207798741164849483943506249999 rfl
  have hInt7 : (0 : Int) * 397252859812207798741164849483943506250000 < (923061134796969666404063147223950542449209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923061134796969666404063147223950542449208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P05LogPositive.lo = N3.frac (463511475731) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G039082P05LogPositive.hi = N3.frac (115877868933) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G039082P05LogValue.lo = N3.frac (463511475731) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G039082P05LogValue.hi = N3.frac (115877868933) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (463511475731 : Int) * 549755813888 = (463511475731 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G039082P05LogPositive.lo = q11EdgeS002G039082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115877868933 : Int) * 137438953472 = (115877868933 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G039082P05LogPositive.hi = q11EdgeS002G039082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P05AtanMagnitude : Rat := ((951711959117253274453 : Rat) / 131550300912500000000)
def q11EdgeS002G039082P05AtanReduced : Rat := ((131550300912500000000 : Rat) / 951711959117253274453)
def q11EdgeS002G039082P05AtanRatio : Rat := ((-425510755467253274453 : Rat) / 3938398137381513097812)
def q11EdgeS002G039082P05AtanDown : Rat := ((-118792972945 : Rat) / 1099511627776)
def q11EdgeS002G039082P05AtanUp : Rat := ((-7424560809 : Rat) / 68719476736)
def q11EdgeS002G039082P05AtanIndex : Nat := 1
theorem q11EdgeS002G039082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P05AtanArgument = q11EdgeS002G039082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P05AtanArgument = N3.frac (951711959117253274453) (131550300912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt5 : (0 : Int) * 131550300912500000000 ≤ (951711959117253274453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951711959117253274453 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P05AtanMagnitude = N3.frac (951711959117253274453) (131550300912500000000) := rfl
  have hInt8 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (951711959117253274453 : Int) * 131550300912500000000 = (951711959117253274453 : Int) * 131550300912500000000 := rfl
  have hBridge11 : q11EdgeS002G039082P05AtanArgument = q11EdgeS002G039082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P05AtanMagnitude = q11EdgeS002G039082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P05AtanMagnitude = N3.frac (951711959117253274453) (131550300912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt5 : (1 : Int) * 131550300912500000000 < (951711959117253274453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820161658204753274452 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131550300912500000000 * (951711959117253274453 : Int) = (131550300912500000000 : Int) * 1 * (951711959117253274453 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P05AtanMagnitude) = N3.frac (131550300912500000000) (951711959117253274453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P05AtanReduced = N3.frac (131550300912500000000) (951711959117253274453) := rfl
  have hInt14 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131550300912500000000 : Int) * 951711959117253274453 = (131550300912500000000 : Int) * 951711959117253274453 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P05AtanMagnitude) = q11EdgeS002G039082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P05AtanIndex_exact : atIdx q11EdgeS002G039082P05AtanReduced = q11EdgeS002G039082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P05AtanReduced = N3.frac (131550300912500000000) (951711959117253274453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (951711959117253274453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951711959117253274452 rfl
  have hInt12 : (1 : Int) * 951711959117253274453 ≤ (131550300912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100690448182746725547 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G039082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (951711959117253274453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951711959117253274452 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (131550300912500000000 : Int) * 8 < (3 : Int) * 951711959117253274453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1802733470051759823358 rfl
  have hBridge25 : q11EdgeS002G039082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G039082P05AtanIndex]
theorem q11EdgeS002G039082P05AtanRatio_exact : (q11EdgeS002G039082P05AtanReduced - (q11EdgeS002G039082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P05AtanReduced * ((q11EdgeS002G039082P05AtanIndex : Rat) / 4)) = q11EdgeS002G039082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P05AtanReduced = N3.frac (131550300912500000000) (951711959117253274453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G039082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G039082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3806847836469013097812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131550300912500000000 : Int) * 4 - (1 : Int) * 951711959117253274453) * (3806847836469013097812 : Int) = (-425510755467253274453 : Int) * 951711959117253274453 * 4 := rfl
  have hBridge16 : (q11EdgeS002G039082P05AtanReduced - ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-425510755467253274453) (3806847836469013097812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131550300912500000000 : Int) * (1 : Int) * (951711959117253274453 : Int) = (32887575228125000000 : Int) * 951711959117253274453 * 4 := rfl
  have hBridge22 : (q11EdgeS002G039082P05AtanReduced * ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (32887575228125000000) (951711959117253274453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 951711959117253274453 + (32887575228125000000 : Int) * 1) * (951711959117253274453 : Int) = (984599534345378274453 : Int) * 1 * 951711959117253274453 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P05AtanReduced * ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (984599534345378274453) (951711959117253274453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3806847836469013097812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (951711959117253274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3938398137381513097812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (984599534345378274453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-425510755467253274453 : Int) * 951711959117253274453 * (3938398137381513097812 : Int) = (-425510755467253274453 : Int) * 3806847836469013097812 * (984599534345378274453 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P05AtanReduced - ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P05AtanReduced * ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-425510755467253274453) (3938398137381513097812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P05AtanRatio = N3.frac (-425510755467253274453) (3938398137381513097812) := rfl
  have hInt35 : (3938398137381513097812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3938398137381513097812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-425510755467253274453 : Int) * 3938398137381513097812 = (-425510755467253274453 : Int) * 3938398137381513097812 := rfl
  have hBridge38 : ((q11EdgeS002G039082P05AtanReduced - ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P05AtanReduced * ((q11EdgeS002G039082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P05AtanDown_exact : rdn q11EdgeS002G039082P05AtanRatio = q11EdgeS002G039082P05AtanDown := by
  have hBridge1 : q11EdgeS002G039082P05AtanRatio = N3.frac (-425510755467253274453) (3938398137381513097812) := rfl
  have hInt2 : 0 < (3938398137381513097812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-118792972945 : Int) * 3938398137381513097812 ≤ (-425510755467253274453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605339314059948689812 rfl
  have hInt4 : (-425510755467253274453 : Int) * 1099511627776 < ((-118792972945 : Int)+1) * 3938398137381513097812 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3333058823321564407999 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P05AtanRatio) = N3.frac (-118792972945) 1099511627776 := root129_rdn_cert (-118792972945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118792972945 : Int) * 1099511627776 = (-118792972945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P05AtanRatio) = q11EdgeS002G039082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P05AtanUp_exact : rup q11EdgeS002G039082P05AtanRatio = q11EdgeS002G039082P05AtanUp := by
  have hBridge1 : q11EdgeS002G039082P05AtanRatio = N3.frac (-425510755467253274453) (3938398137381513097812) := rfl
  have hInt2 : 0 < (3938398137381513097812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-118792972944 : Int)-1) * 3938398137381513097812 < (-425510755467253274453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605339314059948689811 rfl
  have hInt4 : (-425510755467253274453 : Int) * 1099511627776 ≤ (-118792972944 : Int) * 3938398137381513097812 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3333058823321564408000 rfl
  have hBridge5 : (rup q11EdgeS002G039082P05AtanRatio) = N3.frac (-118792972944) 1099511627776 := root129_rup_cert (-118792972944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P05AtanUp = N3.frac (-7424560809) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118792972944 : Int) * 68719476736 = (-7424560809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P05AtanRatio) = q11EdgeS002G039082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P05AtanH0 : Rat := ((1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G039082P05AtanH1 : Rat := ((489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G039082P05AtanH2 : Rat := ((1214307752727046869654727567287304527226631114793402451080161004122504969893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G039082P05AtanH3 : Rat := ((143387581606880943676533307483814648091664190259199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G039082P05AtanH4 : Rat := ((13171178081970917404010711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G039082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P05AtanP1 : Rat := ((14111770421111501973025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P05AtanP2 : Rat := ((199142064418157497730647102477038467827650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P05AtanP3 : Rat := ((2810247094255236284889616615556991393905589369718769155337874390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P05AtanP4 : Rat := ((39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P05AtanP5 : Rat := ((559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P05AtanP6 : Rat := ((7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P05AtanH6_exact : hsum (-q11EdgeS002G039082P05AtanDown ^ 2) 6 0 = q11EdgeS002G039082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge8 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (-14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P05AtanH5_exact : hsum (-q11EdgeS002G039082P05AtanDown ^ 2) 5 1 = q11EdgeS002G039082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge8 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (-14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14111770421111501973025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH6)) = q11EdgeS002G039082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P05AtanDown ^ 2) 5 0 q11EdgeS002G039082P05AtanH6 q11EdgeS002G039082P05AtanH5 q11EdgeS002G039082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_48b3b564d1102237 : q11EdgeS002G039082P05AtanH4 = N3.frac (13171178081970917404010711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanH4_exact : hsum (-q11EdgeS002G039082P05AtanDown ^ 2) 4 2 = q11EdgeS002G039082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge8 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (-14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P05AtanH4 = N3.frac (13171178081970917404010711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48b3b564d1102237
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14111770421111501973025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14111770421111501973025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH5) = N3.frac (-14111770421111501973025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14111770421111501973025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13171178081970917404010711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH5)) = N3.frac (13171178081970917404010711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13171178081970917404010711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13171178081970917404010711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH5)) = q11EdgeS002G039082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P05AtanDown ^ 2) 4 1 q11EdgeS002G039082P05AtanH5 q11EdgeS002G039082P05AtanH4 q11EdgeS002G039082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e014f479bf67dbc6 : q11EdgeS002G039082P05AtanH3 = N3.frac (143387581606880943676533307483814648091664190259199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanH3_exact : hsum (-q11EdgeS002G039082P05AtanDown ^ 2) 3 3 = q11EdgeS002G039082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge8 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (-14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P05AtanH3 = N3.frac (143387581606880943676533307483814648091664190259199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e014f479bf67dbc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P05AtanH4 = N3.frac (13171178081970917404010711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48b3b564d1102237
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14111770421111501973025 : Int) * (13171178081970917404010711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-185868641268349317947355850728195836324733070775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH4) = N3.frac (-185868641268349317947355850728195836324733070775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-185868641268349317947355850728195836324733070775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143387581606880943676533307483814648091664190259199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH4)) = N3.frac (143387581606880943676533307483814648091664190259199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143387581606880943676533307483814648091664190259199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143387581606880943676533307483814648091664190259199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH4)) = q11EdgeS002G039082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P05AtanDown ^ 2) 3 2 q11EdgeS002G039082P05AtanH4 q11EdgeS002G039082P05AtanH3 q11EdgeS002G039082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f98e0659c745d16f : q11EdgeS002G039082P05AtanH2 = N3.frac (1214307752727046869654727567287304527226631114793402451080161004122504969893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanH2_exact : hsum (-q11EdgeS002G039082P05AtanDown ^ 2) 2 4 = q11EdgeS002G039082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge8 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (-14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P05AtanH2 = N3.frac (1214307752727046869654727567287304527226631114793402451080161004122504969893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f98e0659c745d16f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P05AtanH3 = N3.frac (143387581606880943676533307483814648091664190259199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e014f479bf67dbc6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14111770421111501973025 : Int) * (143387581606880943676533307483814648091664190259199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2023452632874694149299520145507600848363045148280297379622418674656106975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH3) = N3.frac (-2023452632874694149299520145507600848363045148280297379622418674656106975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2023452632874694149299520145507600848363045148280297379622418674656106975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214307752727046869654727567287304527226631114793402451080161004122504969893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH3)) = N3.frac (1214307752727046869654727567287304527226631114793402451080161004122504969893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214307752727046869654727567287304527226631114793402451080161004122504969893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214307752727046869654727567287304527226631114793402451080161004122504969893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH3)) = q11EdgeS002G039082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P05AtanDown ^ 2) 2 3 q11EdgeS002G039082P05AtanH3 q11EdgeS002G039082P05AtanH2 q11EdgeS002G039082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3e7fa63173008b13 : q11EdgeS002G039082P05AtanH1 = N3.frac (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanH1_exact : hsum (-q11EdgeS002G039082P05AtanDown ^ 2) 1 5 = q11EdgeS002G039082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge8 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (-14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P05AtanH1 = N3.frac (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e7fa63173008b13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P05AtanH2 = N3.frac (1214307752727046869654727567287304527226631114793402451080161004122504969893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f98e0659c745d16f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14111770421111501973025 : Int) * (1214307752727046869654727567287304527226631114793402451080161004122504969893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3427206445411983962432569303421284672081511006207915287145047039288386737791171479580287544627265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH2) = N3.frac (-3427206445411983962432569303421284672081511006207915287145047039288386737791171479580287544627265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3427206445411983962432569303421284672081511006207915287145047039288386737791171479580287544627265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH2)) = N3.frac (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH2)) = q11EdgeS002G039082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P05AtanDown ^ 2) 1 4 q11EdgeS002G039082P05AtanH2 q11EdgeS002G039082P05AtanH1 q11EdgeS002G039082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a821e2acadeb0729 : q11EdgeS002G039082P05AtanH0 = N3.frac (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanH0_exact : hsum (-q11EdgeS002G039082P05AtanDown ^ 2) 0 6 = q11EdgeS002G039082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge8 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (-14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P05AtanH0 = N3.frac (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a821e2acadeb0729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P05AtanH1 = N3.frac (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e7fa63173008b13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14111770421111501973025 : Int) * (489985798852318245070817444821745253801143233658178874570621564367644369917536795575723954537721791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6914567103008834741395254933046905916135324565944537118446282000571069692977082344701963276561300410684655392485036687775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH1) = N3.frac (-6914567103008834741395254933046905916135324565944537118446282000571069692977082344701963276561300410684655392485036687775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6914567103008834741395254933046905916135324565944537118446282000571069692977082344701963276561300410684655392485036687775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH1)) = N3.frac (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P05AtanDown ^ 2)) * q11EdgeS002G039082P05AtanH1)) = q11EdgeS002G039082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P05AtanDown ^ 2) 0 5 q11EdgeS002G039082P05AtanH1 q11EdgeS002G039082P05AtanH0 q11EdgeS002G039082P05AtanH1_exact hBridge33
theorem q11EdgeS002G039082P05AtanP0_exact : (q11EdgeS002G039082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab2785651ac581ba : q11EdgeS002G039082P05AtanP1 = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanP1_exact : (q11EdgeS002G039082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P05AtanP1 = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab2785651ac581ba
  have hBridge2 : q11EdgeS002G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge10 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14111770421111501973025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05AtanP0 * (q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14111770421111501973025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14111770421111501973025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P05AtanP0 * (q11EdgeS002G039082P05AtanDown ^ 2)) = q11EdgeS002G039082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05AtanDown ^ 2) 0 q11EdgeS002G039082P05AtanP0 q11EdgeS002G039082P05AtanP1 q11EdgeS002G039082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb16df53e4665f6c : q11EdgeS002G039082P05AtanP2 = N3.frac (199142064418157497730647102477038467827650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanP2_exact : (q11EdgeS002G039082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P05AtanP2 = N3.frac (199142064418157497730647102477038467827650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb16df53e4665f6c
  have hBridge2 : q11EdgeS002G039082P05AtanP1 = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab2785651ac581ba
  have hBridge3 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge10 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14111770421111501973025 : Int) * (14111770421111501973025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (199142064418157497730647102477038467827650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05AtanP1 * (q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (199142064418157497730647102477038467827650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199142064418157497730647102477038467827650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (199142064418157497730647102477038467827650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P05AtanP1 * (q11EdgeS002G039082P05AtanDown ^ 2)) = q11EdgeS002G039082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05AtanDown ^ 2) 1 q11EdgeS002G039082P05AtanP1 q11EdgeS002G039082P05AtanP2 q11EdgeS002G039082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e87554b0f5115b7 : q11EdgeS002G039082P05AtanP3 = N3.frac (2810247094255236284889616615556991393905589369718769155337874390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanP3_exact : (q11EdgeS002G039082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P05AtanP3 = N3.frac (2810247094255236284889616615556991393905589369718769155337874390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e87554b0f5115b7
  have hBridge2 : q11EdgeS002G039082P05AtanP2 = N3.frac (199142064418157497730647102477038467827650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb16df53e4665f6c
  have hBridge3 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge10 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199142064418157497730647102477038467827650625 : Int) * (14111770421111501973025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2810247094255236284889616615556991393905589369718769155337874390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05AtanP2 * (q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (2810247094255236284889616615556991393905589369718769155337874390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2810247094255236284889616615556991393905589369718769155337874390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2810247094255236284889616615556991393905589369718769155337874390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P05AtanP2 * (q11EdgeS002G039082P05AtanDown ^ 2)) = q11EdgeS002G039082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05AtanDown ^ 2) 2 q11EdgeS002G039082P05AtanP2 q11EdgeS002G039082P05AtanP3 q11EdgeS002G039082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e0519048472f84e : q11EdgeS002G039082P05AtanP4 = N3.frac (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanP4_exact : (q11EdgeS002G039082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P05AtanP4 = N3.frac (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e0519048472f84e
  have hBridge2 : q11EdgeS002G039082P05AtanP3 = N3.frac (2810247094255236284889616615556991393905589369718769155337874390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e87554b0f5115b7
  have hBridge3 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge10 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2810247094255236284889616615556991393905589369718769155337874390625 : Int) * (14111770421111501973025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05AtanP3 * (q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P05AtanP3 * (q11EdgeS002G039082P05AtanDown ^ 2)) = q11EdgeS002G039082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05AtanDown ^ 2) 3 q11EdgeS002G039082P05AtanP3 q11EdgeS002G039082P05AtanP4 q11EdgeS002G039082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8205ab4196abb500 : q11EdgeS002G039082P05AtanP5 = N3.frac (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanP5_exact : (q11EdgeS002G039082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P05AtanP5 = N3.frac (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8205ab4196abb500
  have hBridge2 : q11EdgeS002G039082P05AtanP4 = N3.frac (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e0519048472f84e
  have hBridge3 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge10 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39657561820725590525168452994150042839238883183922777830123279036829960408189307062890625 : Int) * (14111770421111501973025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05AtanP4 * (q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P05AtanP4 * (q11EdgeS002G039082P05AtanDown ^ 2)) = q11EdgeS002G039082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05AtanDown ^ 2) 4 q11EdgeS002G039082P05AtanP4 q11EdgeS002G039082P05AtanP5 q11EdgeS002G039082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed5f3441f0685054 : q11EdgeS002G039082P05AtanP6 = N3.frac (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanP6_exact : (q11EdgeS002G039082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P05AtanP6 = N3.frac (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed5f3441f0685054
  have hBridge2 : q11EdgeS002G039082P05AtanP5 = N3.frac (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8205ab4196abb500
  have hBridge3 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-118792972945 : Int) * (-118792972945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14111770421111501973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P05AtanDown ^ 2) = (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanDown) := pow_two q11EdgeS002G039082P05AtanDown
  have hBridge10 : (q11EdgeS002G039082P05AtanDown ^ 2) = N3.frac (14111770421111501973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (559638407875116189519201845685839989003988828427419167295593135582763878786476111805532050738422997447275390625 : Int) * (14111770421111501973025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P05AtanP5 * (q11EdgeS002G039082P05AtanDown ^ 2)) = N3.frac (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P05AtanP5 * (q11EdgeS002G039082P05AtanDown ^ 2)) = q11EdgeS002G039082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P05AtanDown ^ 2) 5 q11EdgeS002G039082P05AtanP5 q11EdgeS002G039082P05AtanP6 q11EdgeS002G039082P05AtanP5_exact hBridge19
def q11EdgeS002G039082P05AtanSeries : QI := ⟨((-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005 : Rat) / (9009 * 2 ^ 520)), ((-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G039082P05AtanShifted : QI := ⟨((2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G039082P05AtanPositive : QI := ⟨((21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G039082P05AtanValue : QI := ⟨((788042949119 : Rat) / 549755813888), ((1539146385 : Rat) / 1073741824)⟩
private theorem root158SharedFracBridge_1085c7b75f27c7c6 : q11EdgeS002G039082P05AtanSeries.lo = N3.frac (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6b7057a691bce16 : q11EdgeS002G039082P05AtanSeries.hi = N3.frac (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanSeries_exact : atser q11EdgeS002G039082P05AtanRatio = q11EdgeS002G039082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P05AtanRatio q11EdgeS002G039082P05AtanDown q11EdgeS002G039082P05AtanUp q11EdgeS002G039082P05AtanH0 q11EdgeS002G039082P05AtanP6 q11EdgeS002G039082P05AtanSeries
    q11EdgeS002G039082P05AtanDown_exact q11EdgeS002G039082P05AtanUp_exact q11EdgeS002G039082P05AtanH0_exact q11EdgeS002G039082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P05AtanDown = N3.frac (-118792972945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P05AtanUp = N3.frac (-7424560809) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G039082P05AtanH0 = N3.frac (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a821e2acadeb0729
  have hBridge7 : q11EdgeS002G039082P05AtanP6 = N3.frac (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed5f3441f0685054
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-118792972945 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118792972944 rfl
  have hBridge11 : q11EdgeS002G039082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-118792972945 : Int) * (1782584598411218817890156731265040322994350789864707357273200652082097732364693865533642266546574216774396242784628976221793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-211758523971237607018100270558977570713801974768237561302897774036344993839644929241545433757175669515715418037824081434178504168390385 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanH0) = N3.frac (-211758523971237607018100270558977570713801974768237561302897774036344993839644929241545433757175669515715418037824081434178504168390385) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G039082P05AtanDown) = N3.frac (118792972945) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-118792972945) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (118792972945 : Int) * (7897488730769998891853947970410554047282647543094886809375117219529651090091347475067790126931296182329827936855501447590215087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (938166165127802867377686022140418607481307800354841610313935672215789467570511198184322054589487583261289037169380751837992756382521812744140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G039082P05AtanDown) * q11EdgeS002G039082P05AtanP6) = N3.frac (938166165127802867377686022140418607481307800354841610313935672215789467570511198184322054589487583261289037169380751837992756382521812744140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (938166165127802867377686022140418607481307800354841610313935672215789467570511198184322054589487583261289037169380751837992756382521812744140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (938166165127802867377686022140418607481307800354841610313935672215789467570511198184322054589487583261289037169380751837992756382521812744140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G039082P05AtanDown) * q11EdgeS002G039082P05AtanP6) / (13 : Rat)) = N3.frac (938166165127802867377686022140418607481307800354841610313935672215789467570511198184322054589487583261289037169380751837992756382521812744140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-211758523971237607018100270558977570713801974768237561302897774036344993839644929241545433757175669515715418037824081434178504168390385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (938166165127802867377686022140418607481307800354841610313935672215789467570511198184322054589487583261289037169380751837992756382521812744140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanH0) - (((-q11EdgeS002G039082P05AtanDown) * q11EdgeS002G039082P05AtanP6) / (13 : Rat))) = N3.frac (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-211758523971237607018100270558977570713801974768237561302897774036344993839644929241545433757175669515715418037824081434178504168390385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (938166165127802867377686022140418607481307800354841610313935672215789467570511198184322054589487583261289037169380751837992756382521812744140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3328004512979412654181724507519538770112145190311525691155929997869222999142432171949512523912928210780632646925979613878392645517729915205546129205988411277755 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanH0) + (((-q11EdgeS002G039082P05AtanDown) * q11EdgeS002G039082P05AtanP6) / (13 : Rat))) = N3.frac (-3328004512979412654181724507519538770112145190311525691155929997869222999142432171949512523912928210780632646925979613878392645517729915205546129205988411277755) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7424560809 : Int) * 1099511627776 - (-118792972945 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G039082P05AtanUp - q11EdgeS002G039082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3328004512979412654181724507519538770112145190311525691155929997869222999142432171949512523912928210780632646925979613878392645517729915205546129205988411277755 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanH0) + (((-q11EdgeS002G039082P05AtanDown) * q11EdgeS002G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P05AtanUp - q11EdgeS002G039082P05AtanDown)) = N3.frac (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G039082P05AtanSeries.lo = N3.frac (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1085c7b75f27c7c6
  have hBridge53 : q11EdgeS002G039082P05AtanSeries.hi = N3.frac (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6b7057a691bce16
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanH0) - (((-q11EdgeS002G039082P05AtanDown) * q11EdgeS002G039082P05AtanP6) / (13 : Rat))) = q11EdgeS002G039082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G039082P05AtanDown * q11EdgeS002G039082P05AtanH0) + (((-q11EdgeS002G039082P05AtanDown) * q11EdgeS002G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P05AtanUp - q11EdgeS002G039082P05AtanDown)) = q11EdgeS002G039082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fb24f358199840ce : q11EdgeS002G039082P05AtanShifted.lo = N3.frac (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ebbe212211dfe57 : q11EdgeS002G039082P05AtanShifted.hi = N3.frac (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanShifted_exact : atanS q11EdgeS002G039082P05AtanReduced = q11EdgeS002G039082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P05AtanReduced q11EdgeS002G039082P05AtanRatio q11EdgeS002G039082P05AtanIndex q11EdgeS002G039082P05AtanSeries q11EdgeS002G039082P05AtanShifted
    q11EdgeS002G039082P05AtanIndex_exact q11EdgeS002G039082P05AtanRatio_exact q11EdgeS002G039082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G039082P05AtanSeries.lo = N3.frac (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1085c7b75f27c7c6
  have hBridge9 : q11EdgeS002G039082P05AtanSeries.hi = N3.frac (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6b7057a691bce16
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3328004512980712952486591642293724242938831810501494783767221808341118113984123256151565252433611681148293676716379760483909407239777373165892304438451790184005 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G039082P05AtanSeries.lo) = N3.frac (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3328004512951288821491927733507021960668938555063036570488661272771132854093167197954485255441264373098133647757800733055919893252064824392651421043664043082171 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G039082P05AtanSeries.hi) = N3.frac (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G039082P05AtanShifted.lo = N3.frac (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb24f358199840ce
  have hBridge21 : q11EdgeS002G039082P05AtanShifted.hi = N3.frac (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ebbe212211dfe57
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G039082P05AtanSeries.lo) = q11EdgeS002G039082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G039082P05AtanSeries.hi) = q11EdgeS002G039082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G039082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_37294ab8f852f6a9 : q11EdgeS002G039082P05AtanPositive.lo = N3.frac (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12aa277377969149 : q11EdgeS002G039082P05AtanPositive.hi = N3.frac (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P05AtanPositive_exact : atanP q11EdgeS002G039082P05AtanMagnitude = q11EdgeS002G039082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P05AtanMagnitude q11EdgeS002G039082P05AtanReduced q11EdgeS002G039082P05AtanShifted q11EdgeS002G039082P05AtanPositive
    q11EdgeS002G039082P05AtanReduced_exact q11EdgeS002G039082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P05AtanMagnitude = N3.frac (951711959117253274453) (131550300912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt7 : (1 : Int) * 131550300912500000000 < (951711959117253274453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820161658204753274452 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P05AtanShifted.lo = N3.frac (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb24f358199840ce
  have hBridge24 : q11EdgeS002G039082P05AtanShifted.hi = N3.frac (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ebbe212211dfe57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2025291231969632304436604643245790902971720781176083332059086867513454195916382687117083367802594189553730070990836178978788020703205021441188463957464695765434469109393473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P05AtanShifted.hi) = N3.frac (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2025291231955601785401022639219941109922783365224648965464323646636294935011979582572976619445023163980127314127576829387637748115887364054743744936298278478589510126508753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P05AtanShifted.lo) = N3.frac (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P05AtanPositive.lo = N3.frac (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37294ab8f852f6a9
  have hBridge46 : q11EdgeS002G039082P05AtanPositive.hi = N3.frac (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12aa277377969149
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P05AtanShifted.hi) = q11EdgeS002G039082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P05AtanShifted.lo) = q11EdgeS002G039082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P05AtanValue_exact : atanI q11EdgeS002G039082P05AtanArgument = q11EdgeS002G039082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P05AtanArgument q11EdgeS002G039082P05AtanMagnitude q11EdgeS002G039082P05AtanPositive q11EdgeS002G039082P05AtanValue
    q11EdgeS002G039082P05AtanMagnitude_exact q11EdgeS002G039082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P05AtanArgument = N3.frac (951711959117253274453) (131550300912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt7 : (0 : Int) * 131550300912500000000 ≤ (951711959117253274453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951711959117253274453 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P05AtanPositive.lo = N3.frac (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37294ab8f852f6a9
  have hBridge10 : q11EdgeS002G039082P05AtanPositive.hi = N3.frac (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12aa277377969149
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1576085898238 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12181068306493334724421279201841971553885807121320861394566704337548938131590609514319468360513327154046208479101454461196073323931926577452616623342621097672957197164899991552 rfl
  have hInt13 : (21136081746490864625536363984619607553957712032755843225828695459159162958268318965491522579897293161932946755007016915431441194756527073965915308021150248378050450622752539127 : Int) * 1099511627776 < ((1576085898238 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2563919686774836329053133787517948827274056975080123949660781630040096554314247018152221770368708121839960589551139878664945808179014175556101729183723094327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P05AtanPositive.lo) = N3.frac (1576085898238) 1099511627776 := root129_rdn_cert (1576085898238 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1576085898240 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12862799217641515331020469774872242244124752334669705871845157760962652755964555784925979499005458255903388192392811385837582246707855250633431431857798694813317128443444330495 rfl
  have hInt17 : (21136081746504895144645670928611798202274021513654077194329258000518327145893859499873574501684388470168907962524686441402022312687107703051665122702871369429939001368268979721 : Int) * 1099511627776 ≤ (1576085898240 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1882188775626655722453943214487678137035111761731279472382328206626381929940300747545710631876577019982780876259782954023436885403085502375286920668545497186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G039082P05AtanPositive.hi) = N3.frac (1576085898240) 1099511627776 := root129_rup_cert (1576085898240 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P05AtanValue.lo = N3.frac (788042949119) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G039082P05AtanValue.hi = N3.frac (1539146385) (1073741824) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1576085898238 : Int) * 549755813888 = (788042949119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P05AtanPositive.lo) = q11EdgeS002G039082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1576085898240 : Int) * 1073741824 = (1539146385 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P05AtanPositive.hi) = q11EdgeS002G039082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P05 : EV := ⟨⟨((-315696504597 : Rat) / 549755813888), ((-78924126149 : Rat) / 137438953472)⟩, ⟨((463511475731 : Rat) / 1099511627776), ((115877868933 : Rat) / 274877906944)⟩, ⟨((788042949119 : Rat) / 549755813888), ((1539146385 : Rat) / 1073741824)⟩⟩
theorem q11EdgeS002G039082P05AtU_exact : edge q11EdgeS002G039082P05U q11EdgeS002G039082Y = q11EdgeS002G039082P05 := by
  refine q11Edge082_exact q11EdgeS002G039082P05U q11EdgeS002G039082Y q11EdgeS002G039082P05LogArgument q11EdgeS002G039082P05AtanArgument q11EdgeS002G039082P05LogValue q11EdgeS002G039082P05AtanValue q11EdgeS002G039082P05
    q11EdgeS002G039082P05LogArgument_exact q11EdgeS002G039082P05AtanArgument_exact q11EdgeS002G039082P05LogValue_exact q11EdgeS002G039082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P05U = N3.frac (951711959117253274453) (630279985254337422500) := rfl
  have hBridge5 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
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
  have hInt17 : 0 < (630279985254337422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630279985254337422499 rfl
  have hInt18 : (0 : Int) * 630279985254337422500 ≤ (951711959117253274453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951711959117253274453 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P05LogValue.lo = N3.frac (463511475731) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G039082P05LogValue.hi = N3.frac (115877868933) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (463511475731 : Int) * (1099511627776 : Int) = (463511475731 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.lo) = N3.frac (463511475731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (115877868933 : Int) * (274877906944 : Int) = (115877868933 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.hi) = N3.frac (115877868933) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P05AtanValue.lo = N3.frac (788042949119) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G039082P05AtanValue.hi = N3.frac (1539146385) (1073741824) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((463511475731 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-636000152045 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.lo) - (1 : Rat)) = N3.frac (-636000152045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138600034508325963355465449472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (951711959117253274453 : Int) * (-636000152045 : Int) * (138600034508325963355465449472000 : Int) = (-121057790140323581306976422841277 : Int) * 630279985254337422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.lo) - (1 : Rat))) = N3.frac (-121057790140323581306976422841277) (138600034508325963355465449472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (788042949119 : Int) * (2165625539192593177429147648 : Int) = (647920544303614854819296875 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.lo) = N3.frac (647920544303614854819296875) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138600034508325963355465449472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138600034508325963355465449472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-121057790140323581306976422841277 : Int) * 2165625539192593177429147648 + (647920544303614854819296875 : Int) * 138600034508325963355465449472000) * (138600034508325963355465449472000 : Int) = (-79590875304892230598541422841277 : Int) * 138600034508325963355465449472000 * 2165625539192593177429147648 := rfl
  have hBridge57 : ((q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.lo)) = N3.frac (-79590875304892230598541422841277) (138600034508325963355465449472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((115877868933 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-159000038011 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.hi) - (1 : Rat)) = N3.frac (-159000038011) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (951711959117253274453 : Int) * (-159000038011 : Int) * (173250043135407454194331811840000 : Int) = (-151322237675166548643941215232983 : Int) * 630279985254337422500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.hi) - (1 : Rat))) = N3.frac (-151322237675166548643941215232983) (173250043135407454194331811840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4229737381235533549666304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (1539146385 : Int) * (4229737381235533549666304 : Int) = (1265469813094603601953125 : Int) * 252111994101734969 * 1073741824 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.hi) = N3.frac (1265469813094603601953125) (4229737381235533549666304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4229737381235533549666304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-151322237675166548643941215232983 : Int) * 4229737381235533549666304 + (1265469813094603601953125 : Int) * 173250043135407454194331811840000) * (173250043135407454194331811840000 : Int) = (-99488594130811585107941215232983 : Int) * 173250043135407454194331811840000 * 4229737381235533549666304 := rfl
  have hBridge77 : ((q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.hi)) = N3.frac (-99488594130811585107941215232983) (173250043135407454194331811840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138600034508325963355465449472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-631393009194 : Int) * 138600034508325963355465449472000 ≤ (-79590875304892230598541422841277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5475488788469029048257293058048 rfl
  have hInt80 : (-79590875304892230598541422841277 : Int) * 1099511627776 < ((-631393009194 : Int)+1) * 138600034508325963355465449472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133124545719856934307208156413951 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.lo))) = N3.frac (-631393009194) 1099511627776 := root129_rdn_cert (-631393009194 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173250043135407454194331811840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-631393009192 : Int)-1) * 173250043135407454194331811840000 < (-99488594130811585107941215232983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167519451931265856648760830984191 rfl
  have hInt84 : (-99488594130811585107941215232983 : Int) * 1099511627776 ≤ (-631393009192 : Int) * 173250043135407454194331811840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5730591204141597545570980855808 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.hi))) = N3.frac (-631393009192) 1099511627776 := root129_rup_cert (-631393009192 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P05.g.lo = N3.frac (-315696504597) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-631393009194 : Int) * 549755813888 = (-315696504597 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.lo))) = q11EdgeS002G039082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P05.g.hi = N3.frac (-78924126149) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-631393009192 : Int) * 137438953472 = (-78924126149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P05AtanValue.hi))) = q11EdgeS002G039082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P05.l.lo = N3.frac (463511475731) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (463511475731 : Int) * 1099511627776 = (463511475731 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.lo) = q11EdgeS002G039082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P05.l.hi = N3.frac (115877868933) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (115877868933 : Int) * 274877906944 = (115877868933 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P05LogValue.hi) = q11EdgeS002G039082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P05.a.lo = N3.frac (788042949119) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (788042949119 : Int) * 549755813888 = (788042949119 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G039082P05AtanValue.lo = q11EdgeS002G039082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P05.a.hi = N3.frac (1539146385) (1073741824) := rfl
  have hInt112 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1539146385 : Int) * 1073741824 = (1539146385 : Int) * 1073741824 := rfl
  have hBridge115 : q11EdgeS002G039082P05AtanValue.hi = q11EdgeS002G039082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P05_exact : edge (q11EdgeS002G039082X - pinnedEdge 5) q11EdgeS002G039082Y = q11EdgeS002G039082P05 := by
  rw [q11EdgeS002G039082P05U_exact]
  exact q11EdgeS002G039082P05AtU_exact

end Li2Lean.P0.Q11Data
end
