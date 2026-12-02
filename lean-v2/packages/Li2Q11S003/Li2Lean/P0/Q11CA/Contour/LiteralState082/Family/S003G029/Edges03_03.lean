/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G029.Coordinates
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
def q11EdgeS003G029082P03U : Rat := ((2194294587703617594951 : Rat) / 1291867146925157901250)
def q11EdgeS003G029082P03LogArgument : Rat := ((5089373119113164816764359630398629500692401 : Rat) / 1668920725304547511830291807245304751562500)
def q11EdgeS003G029082P03AtanArgument : Rat := ((2194294587703617594951 : Rat) / 523874394762500000000)
theorem q11EdgeS003G029082P03U_exact : q11EdgeS003G029082X - pinnedEdge 3 = q11EdgeS003G029082P03U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (20 : Int) * 5167468587700631605000) * (1291867146925157901250 : Int) = (2194294587703617594951 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 3) = N3.frac (2194294587703617594951) (1291867146925157901250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P03U = N3.frac (2194294587703617594951) (1291867146925157901250) := rfl
  have hInt9 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2194294587703617594951 : Int) * 1291867146925157901250 = (2194294587703617594951 : Int) * 1291867146925157901250 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 3) = q11EdgeS003G029082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P03LogArgument_exact : q11EdgeS003G029082P03U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P03LogArgument := by
  have hBridge1 : q11EdgeS003G029082P03U = N3.frac (2194294587703617594951) (1291867146925157901250) := rfl
  have hInt2 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194294587703617594951 : Int) * (2194294587703617594951 : Int) * (1668920725304547511830291807245304751562500 : Int) = (4814928737625389129332953380398629500692401 : Int) * 1291867146925157901250 * 1291867146925157901250 := rfl
  have hBridge6 : (q11EdgeS003G029082P03U * q11EdgeS003G029082P03U) = N3.frac (4814928737625389129332953380398629500692401) (1668920725304547511830291807245304751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03U ^ 2) = (q11EdgeS003G029082P03U * q11EdgeS003G029082P03U) := pow_two q11EdgeS003G029082P03U
  have hBridge8 : (q11EdgeS003G029082P03U ^ 2) = N3.frac (4814928737625389129332953380398629500692401) (1668920725304547511830291807245304751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt10 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419099515810000000 : Int) * (419099515810000000 : Int) * (1068109264194910407571386756636995041 : Int) = (175644404152176439956100000000000000 : Int) * 1033493717540126321 * 1033493717540126321 := rfl
  have hBridge14 : (q11EdgeS003G029082Y * q11EdgeS003G029082Y) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G029082Y ^ 2) = (q11EdgeS003G029082Y * q11EdgeS003G029082Y) := pow_two q11EdgeS003G029082Y
  have hBridge16 : (q11EdgeS003G029082Y ^ 2) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := hBridge15.trans hBridge14
  have hInt17 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4814928737625389129332953380398629500692401 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 1668920725304547511830291807245304751562500) * (1668920725304547511830291807245304751562500 : Int) = (5089373119113164816764359630398629500692401 : Int) * 1668920725304547511830291807245304751562500 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P03U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (5089373119113164816764359630398629500692401) (1668920725304547511830291807245304751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P03LogArgument = N3.frac (5089373119113164816764359630398629500692401) (1668920725304547511830291807245304751562500) := rfl
  have hInt23 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5089373119113164816764359630398629500692401 : Int) * 1668920725304547511830291807245304751562500 = (5089373119113164816764359630398629500692401 : Int) * 1668920725304547511830291807245304751562500 := rfl
  have hBridge26 : ((q11EdgeS003G029082P03U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P03AtanArgument_exact : q11EdgeS003G029082P03U / q11EdgeS003G029082Y = q11EdgeS003G029082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P03U = N3.frac (2194294587703617594951) (1291867146925157901250) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523874394762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2194294587703617594951 : Int) * 1033493717540126321 * (523874394762500000000 : Int) = (2194294587703617594951 : Int) * 1291867146925157901250 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P03U / q11EdgeS003G029082Y) = N3.frac (2194294587703617594951) (523874394762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P03AtanArgument = N3.frac (2194294587703617594951) (523874394762500000000) := rfl
  have hInt10 : (523874394762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (523874394762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2194294587703617594951 : Int) * 523874394762500000000 = (2194294587703617594951 : Int) * 523874394762500000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P03U / q11EdgeS003G029082Y) = q11EdgeS003G029082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P03LogK : Int := 2
def q11EdgeS003G029082P03LogDown : Rat := ((838240073017 : Rat) / 1099511627776)
def q11EdgeS003G029082P03LogUp : Rat := ((419120036509 : Rat) / 549755813888)
def q11EdgeS003G029082P03LogY : Rat := ((-261271554759 : Rat) / 1937751700793)
theorem q11EdgeS003G029082P03LogK_exact : logRed q11EdgeS003G029082P03LogArgument = q11EdgeS003G029082P03LogK := by
  have hBridge1 : q11EdgeS003G029082P03LogArgument = N3.frac (5089373119113164816764359630398629500692401) (1668920725304547511830291807245304751562500) := rfl
  have hInt2 : (1668920725304547511830291807245304751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (411295643965121015501156682433590069630101 : Int) * 5089373119113164816764359630398629500692401 + (-1254245910345710515902279276178239696274369 : Int) * 1668920725304547511830291807245304751562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P03LogArgument.num = (5089373119113164816764359630398629500692401 : Int) ∧ q11EdgeS003G029082P03LogArgument.den = (1668920725304547511830291807245304751562500 : Nat) := N3.canonical hInt2 (411295643965121015501156682433590069630101) (-1254245910345710515902279276178239696274369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5089373119113164816764359630398629500692401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5089373119113164816764359630398629500692401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5089373119113164816764359630398629500692401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1668920725304547511830291807245304751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1668920725304547511830291807245304751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1668920725304547511830291807245304751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3337841450609095023660583614490609503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5089373119113164816764359630398629500692401 : Int) * 1 * (3337841450609095023660583614490609503125000 : Int) = (5089373119113164816764359630398629500692401 : Int) * 1668920725304547511830291807245304751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P03LogArgument / pow2z (1 : Int)) = N3.frac (5089373119113164816764359630398629500692401) (3337841450609095023660583614490609503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (3337841450609095023660583614490609503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3337841450609095023660583614490609503124999 rfl
  have hInt41 : (4 : Int) * 3337841450609095023660583614490609503125000 < (5089373119113164816764359630398629500692401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916753554903114355650744433233450489577202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G029082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5089373119113164816764359630398629500692401 : Int) - (Nat.log2 1668920725304547511830291807245304751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G029082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G029082P03LogDown_exact : rdn (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK) = q11EdgeS003G029082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogArgument = N3.frac (5089373119113164816764359630398629500692401) (1668920725304547511830291807245304751562500) := rfl
  have hInt10 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5089373119113164816764359630398629500692401 : Int) * 1 * (6675682901218190047321167228981219006250000 : Int) = (5089373119113164816764359630398629500692401 : Int) * 1668920725304547511830291807245304751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK) = N3.frac (5089373119113164816764359630398629500692401) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6675682901218190047321167228981219006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (838240073017 : Int) * 6675682901218190047321167228981219006250000 ≤ (5089373119113164816764359630398629500692401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60161716475927370974275745167763227480176 rfl
  have hInt18 : (5089373119113164816764359630398629500692401 : Int) * 1099511627776 < ((838240073017 : Int)+1) * 6675682901218190047321167228981219006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6615521184742262676346891483813455778769823 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK)) = N3.frac (838240073017) 1099511627776 := root129_rdn_cert (838240073017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P03LogDown = N3.frac (838240073017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (838240073017 : Int) * 1099511627776 = (838240073017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK)) = q11EdgeS003G029082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P03LogUp_exact : rup (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK) = q11EdgeS003G029082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogArgument = N3.frac (5089373119113164816764359630398629500692401) (1668920725304547511830291807245304751562500) := rfl
  have hInt10 : (1668920725304547511830291807245304751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5089373119113164816764359630398629500692401 : Int) * 1 * (6675682901218190047321167228981219006250000 : Int) = (5089373119113164816764359630398629500692401 : Int) * 1668920725304547511830291807245304751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK) = N3.frac (5089373119113164816764359630398629500692401) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6675682901218190047321167228981219006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((838240073018 : Int)-1) * 6675682901218190047321167228981219006250000 < (5089373119113164816764359630398629500692401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60161716475927370974275745167763227480175 rfl
  have hInt18 : (5089373119113164816764359630398629500692401 : Int) * 1099511627776 ≤ (838240073018 : Int) * 6675682901218190047321167228981219006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6615521184742262676346891483813455778769824 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK)) = N3.frac (838240073018) 1099511627776 := root129_rup_cert (838240073018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P03LogUp = N3.frac (419120036509) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (838240073018 : Int) * 549755813888 = (419120036509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P03LogArgument / pow2z q11EdgeS003G029082P03LogK)) = q11EdgeS003G029082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P03LogY_exact : logCoordinate q11EdgeS003G029082P03LogDown = q11EdgeS003G029082P03LogY := by
  have hBridge1 : q11EdgeS003G029082P03LogDown = N3.frac (838240073017) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((838240073017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-261271554759 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P03LogDown - (1 : Rat)) = N3.frac (-261271554759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((838240073017 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1937751700793 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P03LogDown + (1 : Rat)) = N3.frac (1937751700793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-261271554759 : Int) * 1099511627776 * (1937751700793 : Int) = (-261271554759 : Int) * 1099511627776 * (1937751700793 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P03LogDown - (1 : Rat)) / (q11EdgeS003G029082P03LogDown + (1 : Rat))) = N3.frac (-261271554759) (1937751700793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P03LogDown = ((q11EdgeS003G029082P03LogDown - (1 : Rat)) / (q11EdgeS003G029082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P03LogDown = N3.frac (-261271554759) (1937751700793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt23 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-261271554759 : Int) * 1937751700793 = (-261271554759 : Int) * 1937751700793 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P03LogDown = q11EdgeS003G029082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P03LogH0 : Rat := ((289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388 : Rat) / 287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865)
def q11EdgeS003G029082P03LogH1 : Rat := ((77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649 : Rat) / 229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155)
def q11EdgeS003G029082P03LogH2 : Rat := ((4130119470949020874079296693880276515091998622474709217577476234645146225248 : Rat) / 20382126374215141216201876640904059550134332229208639733237062790399292958865)
def q11EdgeS003G029082P03LogH3 : Rat := ((157316067272111334987082766286555721135442301339095 : Rat) / 1085633490094329045911120456446486413309220497189677)
def q11EdgeS003G029082P03LogH4 : Rat := ((41918063621123472385050068 : Rat) / 371733283738690255486056051)
def q11EdgeS003G029082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P03LogP1 : Rat := ((68262825326185135548081 : Rat) / 3754881653926164196828849)
def q11EdgeS003G029082P03LogP2 : Rat := ((4659813321513262757436607430169975252262782561 : Rat) / 14099136234991286310534031901902420952067798664801)
def q11EdgeS003G029082P03LogP3 : Rat := ((318092022819090430696469743492635354810154867515579816370868863815441 : Rat) / 52940587984974392769355523742607946883465797997944518787628734520517644049)
def q11EdgeS003G029082P03LogP4 : Rat := ((21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721 : Rat) / 198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601)
def q11EdgeS003G029082P03LogP5 : Rat := ((1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401 : Rat) / 746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249)
def q11EdgeS003G029082P03LogP6 : Rat := ((101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481 : Rat) / 2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401)
theorem q11EdgeS003G029082P03LogH6_exact : hsum (q11EdgeS003G029082P03LogY ^ 2) 6 0 = q11EdgeS003G029082P03LogH6 := by
  have hBridge1 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt2 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge6 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge8 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P03LogH5_exact : hsum (q11EdgeS003G029082P03LogY ^ 2) 5 1 = q11EdgeS003G029082P03LogH5 := by
  have hBridge1 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt2 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge6 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge8 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68262825326185135548081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3754881653926164196828849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH6)) = q11EdgeS003G029082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 5 0 q11EdgeS003G029082P03LogH6 q11EdgeS003G029082P03LogH5 q11EdgeS003G029082P03LogH6_exact hBridge32
theorem q11EdgeS003G029082P03LogH4_exact : hsum (q11EdgeS003G029082P03LogY ^ 2) 4 2 = q11EdgeS003G029082P03LogH4 := by
  have hBridge1 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt2 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge6 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge8 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogH4 = N3.frac (41918063621123472385050068) (371733283738690255486056051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41303698193187806165117339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68262825326185135548081 : Int) * (1 : Int) * (41303698193187806165117339 : Int) = (68262825326185135548081 : Int) * 3754881653926164196828849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH5) = N3.frac (68262825326185135548081) (41303698193187806165117339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41303698193187806165117339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (371733283738690255486056051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41303698193187806165117339 + (68262825326185135548081 : Int) * 9) * (371733283738690255486056051 : Int) = (41918063621123472385050068 : Int) * 9 * 41303698193187806165117339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH5)) = N3.frac (41918063621123472385050068) (371733283738690255486056051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371733283738690255486056051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371733283738690255486056051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41918063621123472385050068 : Int) * 371733283738690255486056051 = (41918063621123472385050068 : Int) * 371733283738690255486056051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH5)) = q11EdgeS003G029082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 4 1 q11EdgeS003G029082P03LogH5 q11EdgeS003G029082P03LogH4 q11EdgeS003G029082P03LogH5_exact hBridge32
theorem q11EdgeS003G029082P03LogH3_exact : hsum (q11EdgeS003G029082P03LogY ^ 2) 3 3 = q11EdgeS003G029082P03LogH3 := by
  have hBridge1 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt2 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge6 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge8 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogH3 = N3.frac (157316067272111334987082766286555721135442301339095) (1085633490094329045911120456446486413309220497189677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P03LogH4 = N3.frac (41918063621123472385050068) (371733283738690255486056051) := rfl
  have hInt19 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (371733283738690255486056051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155090498584904149415874350920926630472745785312811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68262825326185135548081 : Int) * (41918063621123472385050068 : Int) * (155090498584904149415874350920926630472745785312811 : Int) = (317938383886740795886916480804155808956645146612 : Int) * 3754881653926164196828849 * 371733283738690255486056051 := rfl
  have hBridge23 : ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH4) = N3.frac (317938383886740795886916480804155808956645146612) (155090498584904149415874350920926630472745785312811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155090498584904149415874350920926630472745785312811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1085633490094329045911120456446486413309220497189677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155090498584904149415874350920926630472745785312811 + (317938383886740795886916480804155808956645146612 : Int) * 7) * (1085633490094329045911120456446486413309220497189677 : Int) = (157316067272111334987082766286555721135442301339095 : Int) * 7 * 155090498584904149415874350920926630472745785312811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH4)) = N3.frac (157316067272111334987082766286555721135442301339095) (1085633490094329045911120456446486413309220497189677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1085633490094329045911120456446486413309220497189677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1085633490094329045911120456446486413309220497189677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157316067272111334987082766286555721135442301339095 : Int) * 1085633490094329045911120456446486413309220497189677 = (157316067272111334987082766286555721135442301339095 : Int) * 1085633490094329045911120456446486413309220497189677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH4)) = q11EdgeS003G029082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 3 2 q11EdgeS003G029082P03LogH4 q11EdgeS003G029082P03LogH3 q11EdgeS003G029082P03LogH4_exact hBridge32
theorem q11EdgeS003G029082P03LogH2_exact : hsum (q11EdgeS003G029082P03LogY ^ 2) 2 4 = q11EdgeS003G029082P03LogH2 := by
  have hBridge1 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt2 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge6 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge8 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogH2 = N3.frac (4130119470949020874079296693880276515091998622474709217577476234645146225248) (20382126374215141216201876640904059550134332229208639733237062790399292958865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P03LogH3 = N3.frac (157316067272111334987082766286555721135442301339095) (1085633490094329045911120456446486413309220497189677) := rfl
  have hInt19 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1085633490094329045911120456446486413309220497189677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4076425274843028243240375328180811910026866445841727946647412558079858591773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68262825326185135548081 : Int) * (157316067272111334987082766286555721135442301339095 : Int) * (4076425274843028243240375328180811910026866445841727946647412558079858591773 : Int) = (10738839221198526167784273139892921013026435326596254186012735313057526695 : Int) * 3754881653926164196828849 * 1085633490094329045911120456446486413309220497189677 := rfl
  have hBridge23 : ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH3) = N3.frac (10738839221198526167784273139892921013026435326596254186012735313057526695) (4076425274843028243240375328180811910026866445841727946647412558079858591773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4076425274843028243240375328180811910026866445841727946647412558079858591773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20382126374215141216201876640904059550134332229208639733237062790399292958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4076425274843028243240375328180811910026866445841727946647412558079858591773 + (10738839221198526167784273139892921013026435326596254186012735313057526695 : Int) * 5) * (20382126374215141216201876640904059550134332229208639733237062790399292958865 : Int) = (4130119470949020874079296693880276515091998622474709217577476234645146225248 : Int) * 5 * 4076425274843028243240375328180811910026866445841727946647412558079858591773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH3)) = N3.frac (4130119470949020874079296693880276515091998622474709217577476234645146225248) (20382126374215141216201876640904059550134332229208639733237062790399292958865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20382126374215141216201876640904059550134332229208639733237062790399292958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20382126374215141216201876640904059550134332229208639733237062790399292958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4130119470949020874079296693880276515091998622474709217577476234645146225248 : Int) * 20382126374215141216201876640904059550134332229208639733237062790399292958865 = (4130119470949020874079296693880276515091998622474709217577476234645146225248 : Int) * 20382126374215141216201876640904059550134332229208639733237062790399292958865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH3)) = q11EdgeS003G029082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 2 3 q11EdgeS003G029082P03LogH3 q11EdgeS003G029082P03LogH2 q11EdgeS003G029082P03LogH3_exact hBridge32
theorem q11EdgeS003G029082P03LogH1_exact : hsum (q11EdgeS003G029082P03LogY ^ 2) 1 5 = q11EdgeS003G029082P03LogH1 := by
  have hBridge1 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt2 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge6 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge8 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogH1 = N3.frac (77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649) (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P03LogH2 = N3.frac (4130119470949020874079296693880276515091998622474709217577476234645146225248) (20382126374215141216201876640904059550134332229208639733237062790399292958865) := rfl
  have hInt19 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20382126374215141216201876640904059550134332229208639733237062790399292958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76532472390545041730559599401771841372740636051185086398549860039913800246339756142820327367202296385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68262825326185135548081 : Int) * (4130119470949020874079296693880276515091998622474709217577476234645146225248 : Int) * (76532472390545041730559599401771841372740636051185086398549860039913800246339756142820327367202296385 : Int) = (281933624021669175309897028024011589185981641057441083005242941373055115109614256337805676760149088 : Int) * 3754881653926164196828849 * 20382126374215141216201876640904059550134332229208639733237062790399292958865 := rfl
  have hBridge23 : ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH2) = N3.frac (281933624021669175309897028024011589185981641057441083005242941373055115109614256337805676760149088) (76532472390545041730559599401771841372740636051185086398549860039913800246339756142820327367202296385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76532472390545041730559599401771841372740636051185086398549860039913800246339756142820327367202296385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76532472390545041730559599401771841372740636051185086398549860039913800246339756142820327367202296385 + (281933624021669175309897028024011589185981641057441083005242941373055115109614256337805676760149088 : Int) * 3) * (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 : Int) = (77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649 : Int) * 3 * 76532472390545041730559599401771841372740636051185086398549860039913800246339756142820327367202296385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH2)) = N3.frac (77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649) (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649 : Int) * 229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 = (77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649 : Int) * 229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH2)) = q11EdgeS003G029082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 1 4 q11EdgeS003G029082P03LogH2 q11EdgeS003G029082P03LogH1 q11EdgeS003G029082P03LogH2_exact hBridge32
theorem q11EdgeS003G029082P03LogH0_exact : hsum (q11EdgeS003G029082P03LogY ^ 2) 0 6 = q11EdgeS003G029082P03LogH0 := by
  have hBridge1 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt2 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge6 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge8 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P03LogH0 = N3.frac (289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388) (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P03LogH1 = N3.frac (77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649) (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155) := rfl
  have hInt19 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68262825326185135548081 : Int) * (77378273262610049256489290485843876140298580974357409647565588864032965591668598911833744397482743649 : Int) * (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) = (1760686517255790462759339769312837581337328209106419465501757077265232862143860020556841982888251781425567095145399078962523 : Int) * 3754881653926164196828849 * 229597417171635125191678798205315524118221908153555259195649580119741400739019268428460982101606889155 := rfl
  have hBridge23 : ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH1) = N3.frac (1760686517255790462759339769312837581337328209106419465501757077265232862143860020556841982888251781425567095145399078962523) (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 + (1760686517255790462759339769312837581337328209106419465501757077265232862143860020556841982888251781425567095145399078962523 : Int) * 1) * (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) = (289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388 : Int) * 1 * 287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH1)) = N3.frac (289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388) (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388 : Int) * 287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 = (289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388 : Int) * 287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P03LogY ^ 2) * q11EdgeS003G029082P03LogH1)) = q11EdgeS003G029082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 0 5 q11EdgeS003G029082P03LogH1 q11EdgeS003G029082P03LogH0 q11EdgeS003G029082P03LogH1_exact hBridge32
theorem q11EdgeS003G029082P03LogP0_exact : (q11EdgeS003G029082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P03LogP0 := by
  have hBridge1 : q11EdgeS003G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P03LogP1_exact : (q11EdgeS003G029082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P03LogP1 := by
  have hBridge1 : q11EdgeS003G029082P03LogP1 = N3.frac (68262825326185135548081) (3754881653926164196828849) := rfl
  have hBridge2 : q11EdgeS003G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt4 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge8 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge10 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (68262825326185135548081 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1 * 3754881653926164196828849 := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogP0 * (q11EdgeS003G029082P03LogY ^ 2)) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68262825326185135548081 : Int) * 3754881653926164196828849 = (68262825326185135548081 : Int) * 3754881653926164196828849 := rfl
  have hBridge19 : (q11EdgeS003G029082P03LogP0 * (q11EdgeS003G029082P03LogY ^ 2)) = q11EdgeS003G029082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 0 q11EdgeS003G029082P03LogP0 q11EdgeS003G029082P03LogP1 q11EdgeS003G029082P03LogP0_exact hBridge19
theorem q11EdgeS003G029082P03LogP2_exact : (q11EdgeS003G029082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P03LogP2 := by
  have hBridge1 : q11EdgeS003G029082P03LogP2 = N3.frac (4659813321513262757436607430169975252262782561) (14099136234991286310534031901902420952067798664801) := rfl
  have hBridge2 : q11EdgeS003G029082P03LogP1 = N3.frac (68262825326185135548081) (3754881653926164196828849) := rfl
  have hBridge3 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt4 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge8 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge10 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge9.trans hBridge8
  have hInt11 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14099136234991286310534031901902420952067798664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68262825326185135548081 : Int) * (68262825326185135548081 : Int) * (14099136234991286310534031901902420952067798664801 : Int) = (4659813321513262757436607430169975252262782561 : Int) * 3754881653926164196828849 * 3754881653926164196828849 := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogP1 * (q11EdgeS003G029082P03LogY ^ 2)) = N3.frac (4659813321513262757436607430169975252262782561) (14099136234991286310534031901902420952067798664801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14099136234991286310534031901902420952067798664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14099136234991286310534031901902420952067798664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4659813321513262757436607430169975252262782561 : Int) * 14099136234991286310534031901902420952067798664801 = (4659813321513262757436607430169975252262782561 : Int) * 14099136234991286310534031901902420952067798664801 := rfl
  have hBridge19 : (q11EdgeS003G029082P03LogP1 * (q11EdgeS003G029082P03LogY ^ 2)) = q11EdgeS003G029082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 1 q11EdgeS003G029082P03LogP1 q11EdgeS003G029082P03LogP2 q11EdgeS003G029082P03LogP1_exact hBridge19
theorem q11EdgeS003G029082P03LogP3_exact : (q11EdgeS003G029082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P03LogP3 := by
  have hBridge1 : q11EdgeS003G029082P03LogP3 = N3.frac (318092022819090430696469743492635354810154867515579816370868863815441) (52940587984974392769355523742607946883465797997944518787628734520517644049) := rfl
  have hBridge2 : q11EdgeS003G029082P03LogP2 = N3.frac (4659813321513262757436607430169975252262782561) (14099136234991286310534031901902420952067798664801) := rfl
  have hBridge3 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt4 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge8 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge10 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge9.trans hBridge8
  have hInt11 : (14099136234991286310534031901902420952067798664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52940587984974392769355523742607946883465797997944518787628734520517644049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4659813321513262757436607430169975252262782561 : Int) * (68262825326185135548081 : Int) * (52940587984974392769355523742607946883465797997944518787628734520517644049 : Int) = (318092022819090430696469743492635354810154867515579816370868863815441 : Int) * 14099136234991286310534031901902420952067798664801 * 3754881653926164196828849 := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogP2 * (q11EdgeS003G029082P03LogY ^ 2)) = N3.frac (318092022819090430696469743492635354810154867515579816370868863815441) (52940587984974392769355523742607946883465797997944518787628734520517644049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52940587984974392769355523742607946883465797997944518787628734520517644049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52940587984974392769355523742607946883465797997944518787628734520517644049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318092022819090430696469743492635354810154867515579816370868863815441 : Int) * 52940587984974392769355523742607946883465797997944518787628734520517644049 = (318092022819090430696469743492635354810154867515579816370868863815441 : Int) * 52940587984974392769355523742607946883465797997944518787628734520517644049 := rfl
  have hBridge19 : (q11EdgeS003G029082P03LogP2 * (q11EdgeS003G029082P03LogY ^ 2)) = q11EdgeS003G029082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 2 q11EdgeS003G029082P03LogP2 q11EdgeS003G029082P03LogP3 q11EdgeS003G029082P03LogP2_exact hBridge19
theorem q11EdgeS003G029082P03LogP4_exact : (q11EdgeS003G029082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P03LogP4 := by
  have hBridge1 : q11EdgeS003G029082P03LogP4 = N3.frac (21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721) (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601) := rfl
  have hBridge2 : q11EdgeS003G029082P03LogP3 = N3.frac (318092022819090430696469743492635354810154867515579816370868863815441) (52940587984974392769355523742607946883465797997944518787628734520517644049) := rfl
  have hBridge3 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt4 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge8 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge10 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge9.trans hBridge8
  have hInt11 : (52940587984974392769355523742607946883465797997944518787628734520517644049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318092022819090430696469743492635354810154867515579816370868863815441 : Int) * (68262825326185135548081 : Int) * (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 : Int) = (21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721 : Int) * 52940587984974392769355523742607946883465797997944518787628734520517644049 * 3754881653926164196828849 := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogP3 * (q11EdgeS003G029082P03LogY ^ 2)) = N3.frac (21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721) (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721 : Int) * 198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 = (21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721 : Int) * 198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 := rfl
  have hBridge19 : (q11EdgeS003G029082P03LogP3 * (q11EdgeS003G029082P03LogY ^ 2)) = q11EdgeS003G029082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 3 q11EdgeS003G029082P03LogP3 q11EdgeS003G029082P03LogP4 q11EdgeS003G029082P03LogP3_exact hBridge19
theorem q11EdgeS003G029082P03LogP5_exact : (q11EdgeS003G029082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P03LogP5 := by
  have hBridge1 : q11EdgeS003G029082P03LogP5 = N3.frac (1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401) (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249) := rfl
  have hBridge2 : q11EdgeS003G029082P03LogP4 = N3.frac (21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721) (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601) := rfl
  have hBridge3 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt4 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge8 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge10 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge9.trans hBridge8
  have hInt11 : (198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21713860191352466309816028890478685665330978141824552509637763297595853028123415418365718721 : Int) * (68262825326185135548081 : Int) * (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 : Int) = (1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401 : Int) * 198785642572844264235219738705900886682443210522558665970259376727048831808674691280052798356369601 * 3754881653926164196828849 := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogP4 * (q11EdgeS003G029082P03LogY ^ 2)) = N3.frac (1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401) (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401 : Int) * 746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 = (1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401 : Int) * 746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 := rfl
  have hBridge19 : (q11EdgeS003G029082P03LogP4 * (q11EdgeS003G029082P03LogY ^ 2)) = q11EdgeS003G029082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 4 q11EdgeS003G029082P03LogP4 q11EdgeS003G029082P03LogP5 q11EdgeS003G029082P03LogP4_exact hBridge19
theorem q11EdgeS003G029082P03LogP6_exact : (q11EdgeS003G029082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P03LogP6 := by
  have hBridge1 : q11EdgeS003G029082P03LogP6 = N3.frac (101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481) (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401) := rfl
  have hBridge2 : q11EdgeS003G029082P03LogP5 = N3.frac (1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401) (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249) := rfl
  have hBridge3 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hInt4 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge8 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge10 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge9.trans hBridge8
  have hInt11 : (746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1482249445399498350813751625732634982157466356665193051682072086995333822343632226434428621458459911294713817324401 : Int) * (68262825326185135548081 : Int) * (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 : Int) = (101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481 : Int) * 746416562360696788797695633769724441989316468782151444883023036653200910682127211438567455890367290501888107853884383419249 * 3754881653926164196828849 := rfl
  have hBridge15 : (q11EdgeS003G029082P03LogP5 * (q11EdgeS003G029082P03LogY ^ 2)) = N3.frac (101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481) (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481 : Int) * 2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 = (101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481 : Int) * 2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 := rfl
  have hBridge19 : (q11EdgeS003G029082P03LogP5 * (q11EdgeS003G029082P03LogY ^ 2)) = q11EdgeS003G029082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03LogY ^ 2) 5 q11EdgeS003G029082P03LogP5 q11EdgeS003G029082P03LogP6 q11EdgeS003G029082P03LogP5_exact hBridge19
def q11EdgeS003G029082P03LogPositive : QI := ⟨((1225930746219 : Rat) / 1099511627776), ((1225930746243 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P03LogPositive_exact : logPos q11EdgeS003G029082P03LogArgument q11EdgeS003G029082P03LogK = q11EdgeS003G029082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P03LogArgument q11EdgeS003G029082P03LogK q11EdgeS003G029082P03LogDown q11EdgeS003G029082P03LogUp q11EdgeS003G029082P03LogY q11EdgeS003G029082P03LogH0 q11EdgeS003G029082P03LogP6 q11EdgeS003G029082P03LogPositive
    q11EdgeS003G029082P03LogDown_exact q11EdgeS003G029082P03LogUp_exact q11EdgeS003G029082P03LogY_exact q11EdgeS003G029082P03LogH0_exact q11EdgeS003G029082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P03LogDown = N3.frac (838240073017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P03LogUp = N3.frac (419120036509) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082P03LogY = N3.frac (-261271554759) (1937751700793) := rfl
  have hBridge7 : q11EdgeS003G029082P03LogH0 = N3.frac (289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388) (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865) := rfl
  have hBridge8 : q11EdgeS003G029082P03LogP6 = N3.frac (101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481) (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (838240073017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838240073016 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1937751700793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1937751700792 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-261271554759 : Int) * 1 < (0 : Int) * 1937751700793 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261271554758 rfl
  have hBridge16 : q11EdgeS003G029082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082P03LogY) = N3.frac (261271554759) (1937751700793) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-261271554759) (1937751700793))
  have hInt18 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-261271554759 : Int) * (289131063026124054149872158770656747747224168690234725745465626188747583474762836424405312500679658624652488618890886695373388 : Int) * (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 : Int) = (-75541722365957851061345404923097186591431729280198915456169769448725588725455421911397172369031832653068319307536174585076312694793353492 : Int) * 1937751700793 * 287370376508868263687112819001343910165886840481128306279963869111482350612618976403848470517791406843226921523745487616410865 := rfl
  have hBridge22 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0) = N3.frac (-75541722365957851061345404923097186591431729280198915456169769448725588725455421911397172369031832653068319307536174585076312694793353492) (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-75541722365957851061345404923097186591431729280198915456169769448725588725455421911397172369031832653068319307536174585076312694793353492 : Int) * (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 : Int) = (-151083444731915702122690809846194373182863458560397830912339538897451177450910843822794344738063665306136638615072349170152625389586706984 : Int) * 1 * 556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) = N3.frac (-151083444731915702122690809846194373182863458560397830912339538897451177450910843822794344738063665306136638615072349170152625389586706984) (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5430948039664004112186050880527079131935568917140346971993164537907368574106577103476869771117582175391198363475519079152434713386185388457165350690154067419993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261271554759 : Int) * (101182534981140747273090991597315748084314068692347725340829706103341582266490915261167025815395056528926289072425971625468122692110024481 : Int) * (5430948039664004112186050880527079131935568917140346971993164537907368574106577103476869771117582175391198363475519079152434713386185388457165350690154067419993 : Int) = (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079 : Int) * 1937751700793 * 2802705856194815036531028488612846290092575745951833976176287289439391410974450294418077758695320206786973501039090350341809048891625698321465114401 := rfl
  have hBridge32 : ((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) = N3.frac (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079) (5430948039664004112186050880527079131935568917140346971993164537907368574106577103476869771117582175391198363475519079152434713386185388457165350690154067419993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1937751700793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-261271554759 : Int) * (-261271554759 : Int) * (3754881653926164196828849 : Int) = (68262825326185135548081 : Int) * 1937751700793 * 1937751700793 := rfl
  have hBridge37 : (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) = N3.frac (68262825326185135548081) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082P03LogY ^ 2) = (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogY) := pow_two q11EdgeS003G029082P03LogY
  have hBridge39 : (q11EdgeS003G029082P03LogY ^ 2) = N3.frac (68262825326185135548081) (3754881653926164196828849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3754881653926164196828849 - (68262825326185135548081 : Int) * 1) * (3754881653926164196828849 : Int) = (3686618828599979061280768 : Int) * 1 * 3754881653926164196828849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2)) = N3.frac (3686618828599979061280768) (3754881653926164196828849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5430948039664004112186050880527079131935568917140346971993164537907368574106577103476869771117582175391198363475519079152434713386185388457165350690154067419993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3754881653926164196828849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5332214739508051568149205502077926584049118544573669442869771450842833434360383981989683766691571091483739468496879400518490082731167330176934080226675944062976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3686618828599979061280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079 : Int) * 3754881653926164196828849 * (5332214739508051568149205502077926584049118544573669442869771450842833434360383981989683766691571091483739468496879400518490082731167330176934080226675944062976 : Int) = (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079 : Int) * 5430948039664004112186050880527079131935568917140346971993164537907368574106577103476869771117582175391198363475519079152434713386185388457165350690154067419993 * (3686618828599979061280768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))) = N3.frac (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079) (5332214739508051568149205502077926584049118544573669442869771450842833434360383981989683766691571091483739468496879400518490082731167330176934080226675944062976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5332214739508051568149205502077926584049118544573669442869771450842833434360383981989683766691571091483739468496879400518490082731167330176934080226675944062976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079 : Int) * (2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 : Int) = (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079 : Int) * 1 * 5332214739508051568149205502077926584049118544573669442869771450842833434360383981989683766691571091483739468496879400518490082731167330176934080226675944062976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2)))) = N3.frac (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079) (2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G029082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G029082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G029082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((419120036509 : Int) * 1099511627776 - (838240073017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G029082P03LogUp - q11EdgeS003G029082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (838240073017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (838240073017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (838240073017 : Int) = (1 : Int) * 1099511627776 * (838240073017 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082P03LogUp - q11EdgeS003G029082P03LogDown) / q11EdgeS003G029082P03LogDown) = N3.frac (1) (838240073017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-151083444731915702122690809846194373182863458560397830912339538897451177450910843822794344738063665306136638615072349170152625389586706984 : Int) * 2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 - (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079 : Int) * 556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945) * (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) = (-278493536029390277167992666848010419112266271299211566100651860023822387017098359880739436404173788273448163768273559273859319465434212742663762937862533776447271 : Int) * 556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 * 2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) = N3.frac (-278493536029390277167992666848010419112266271299211566100651860023822387017098359880739436404173788273448163768273559273859319465434212742663762937862533776447271) (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-278493536029390277167992666848010419112266271299211566100651860023822387017098359880739436404173788273448163768273559273859319465434212742663762937862533776447271 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880) * (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 : Int) = (109145180216811423392519275683394457635930686942188368639572553051582028398812285812707635573812220603740332152813562142839033791238752300061417154898177581111285984450747201417 : Int) * 1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) + ((q11EdgeS003G029082P03LogK : Rat) * L2.lo)) = N3.frac (109145180216811423392519275683394457635930686942188368639572553051582028398812285812707635573812220603740332152813562142839033791238752300061417154898177581111285984450747201417) (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-151083444731915702122690809846194373182863458560397830912339538897451177450910843822794344738063665306136638615072349170152625389586706984 : Int) * 2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 + (26436118228979547783447572938307690353023912547306816245655680496673086724021184497434029371572156137115265402861005562517274856960554758440422055079 : Int) * 556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945) * (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) = (-278493536009034466131678415054755787949769349727383153439225611514667513034660083103243124341149585657337603542694804913656345182295911102804135773863408794036441 : Int) * 556852435837584251607283666215526929676660227911483457913655410189363762625003967014624108576502015976463186295083357764359273232034315945 * 2666107369754025784074602751038963292024559272286834721434885725421416717180191990994841883345785545741869734248439700259245041365583665088467040113337972031488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) = N3.frac (-278493536009034466131678415054755787949769349727383153439225611514667513034660083103243124341149585657337603542694804913656345182295911102804135773863408794036441) (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (838240073017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-278493536009034466131678415054755787949769349727383153439225611514667513034660083103243124341149585657337603542694804913656345182295911102804135773863408794036441 : Int) * 838240073017 + (1 : Int) * 1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880) * (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) = (-278493536007809934675360789337867253533492527583194457102133142863360432136828770449151911976248172127702158155073951721523051907573714237306066983318253550659801 : Int) * 1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 * 838240073017 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) + ((q11EdgeS003G029082P03LogUp - q11EdgeS003G029082P03LogDown) / q11EdgeS003G029082P03LogDown)) = N3.frac (-278493536007809934675360789337867253533492527583194457102133142863360432136828770449151911976248172127702158155073951721523051907573714237306066983318253550659801) (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-278493536007809934675360789337867253533492527583194457102133142863360432136828770449151911976248172127702158155073951721523051907573714237306066983318253550659801 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880) * (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 : Int) = (109145180218869485230162401235081103661827826284908124835916702431323965808763920357095645150624427251499963678175182323212941572194238318676883714918221874315172934074548455543 : Int) * 1026451337355299926868722059150000867429455319830431367752431004287245436114373916533014125088127435110619847685649284599809340925749711059059810443635119232122880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) + ((q11EdgeS003G029082P03LogUp - q11EdgeS003G029082P03LogDown) / q11EdgeS003G029082P03LogDown)) + ((q11EdgeS003G029082P03LogK : Rat) * L2.hi)) = N3.frac (109145180218869485230162401235081103661827826284908124835916702431323965808763920357095645150624427251499963678175182323212941572194238318676883714918221874315172934074548455543) (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1225930746219 : Int) * 97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 ≤ (109145180216811423392519275683394457635930686942188368639572553051582028398812285812707635573812220603740332152813562142839033791238752300061417154898177581111285984450747201417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4157994802747836522166601973349382993333643314232558183804455673072423838943846967002721661752288642950051110405670212421494273793665056318628768200327096095680729482203758592 rfl
  have hInt115 : (109145180216811423392519275683394457635930686942188368639572553051582028398812285812707635573812220603740332152813562142839033791238752300061417154898177581111285984450747201417 : Int) * 1099511627776 < ((1225930746219 : Int)+1) * 97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93732032944911839731030310711091312524154389964273851246931228176953271591275223136930052413577247328750602698726837550469258606851105666934603276366315591904319270517796241407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) + ((q11EdgeS003G029082P03LogK : Rat) * L2.lo))) = N3.frac (1225930746219) 1099511627776 := root129_rdn_cert (1225930746219 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1225930746243 : Int)-1) * 97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 < (109145180218869485230162401235081103661827826284908124835916702431323965808763920357095645150624427251499963678175182323212941572194238318676883714918221874315172934074548455543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15550277777234089409959804447298515546798748344803086091042087550312548275837770114015154273853683326155845059924064222412662944065013638828395751392699503244708486270699962367 rfl
  have hInt119 : (109145180218869485230162401235081103661827826284908124835916702431323965808763920357095645150624427251499963678175182323212941572194238318676883714918221874315172934074548455543 : Int) * 1099511627776 ≤ (1225930746243 : Int) * 97890027747659676253196912684440695517488033278506409430735683850025695430219070103932774075329535971700653809132507762890752880644770723253232044566642688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82339749970425586843237108237142179970689284933703323339693596299713147154381299989917619801475852645544808749208443540478089936579757084424836293173943184755291513729300037632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) + ((q11EdgeS003G029082P03LogUp - q11EdgeS003G029082P03LogDown) / q11EdgeS003G029082P03LogDown)) + ((q11EdgeS003G029082P03LogK : Rat) * L2.hi))) = N3.frac (1225930746243) 1099511627776 := root129_rup_cert (1225930746243 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082P03LogPositive.lo = N3.frac (1225930746219) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G029082P03LogPositive.hi = N3.frac (1225930746243) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1225930746219 : Int) * 1099511627776 = (1225930746219 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) + ((q11EdgeS003G029082P03LogK : Rat) * L2.lo))) = q11EdgeS003G029082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1225930746243 : Int) * 1099511627776 = (1225930746243 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082P03LogY * q11EdgeS003G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P03LogY) * q11EdgeS003G029082P03LogP6) / ((1 : Rat) - (q11EdgeS003G029082P03LogY ^ 2))))) + ((q11EdgeS003G029082P03LogUp - q11EdgeS003G029082P03LogDown) / q11EdgeS003G029082P03LogDown)) + ((q11EdgeS003G029082P03LogK : Rat) * L2.hi))) = q11EdgeS003G029082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082P03LogValue : QI := ⟨((1225930746219 : Rat) / 1099511627776), ((1225930746243 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P03LogValue_exact : logI q11EdgeS003G029082P03LogArgument = q11EdgeS003G029082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P03LogArgument q11EdgeS003G029082P03LogK q11EdgeS003G029082P03LogPositive q11EdgeS003G029082P03LogValue q11EdgeS003G029082P03LogK_exact q11EdgeS003G029082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P03LogArgument = N3.frac (5089373119113164816764359630398629500692401) (1668920725304547511830291807245304751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1668920725304547511830291807245304751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1668920725304547511830291807245304751562499 rfl
  have hInt7 : (0 : Int) * 1668920725304547511830291807245304751562500 < (5089373119113164816764359630398629500692401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089373119113164816764359630398629500692400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P03LogPositive.lo = N3.frac (1225930746219) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G029082P03LogPositive.hi = N3.frac (1225930746243) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G029082P03LogValue.lo = N3.frac (1225930746219) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G029082P03LogValue.hi = N3.frac (1225930746243) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1225930746219 : Int) * 1099511627776 = (1225930746219 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G029082P03LogPositive.lo = q11EdgeS003G029082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1225930746243 : Int) * 1099511627776 = (1225930746243 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G029082P03LogPositive.hi = q11EdgeS003G029082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P03AtanMagnitude : Rat := ((2194294587703617594951 : Rat) / 523874394762500000000)
def q11EdgeS003G029082P03AtanReduced : Rat := ((523874394762500000000 : Rat) / 2194294587703617594951)
def q11EdgeS003G029082P03AtanRatio : Rat := ((-98797008653617594951 : Rat) / 9301052745576970379804)
def q11EdgeS003G029082P03AtanDown : Rat := ((-11679157487 : Rat) / 1099511627776)
def q11EdgeS003G029082P03AtanUp : Rat := ((-5839578743 : Rat) / 549755813888)
def q11EdgeS003G029082P03AtanIndex : Nat := 1
theorem q11EdgeS003G029082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P03AtanArgument = q11EdgeS003G029082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P03AtanArgument = N3.frac (2194294587703617594951) (523874394762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523874394762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523874394762499999999 rfl
  have hInt5 : (0 : Int) * 523874394762500000000 ≤ (2194294587703617594951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194294587703617594951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P03AtanMagnitude = N3.frac (2194294587703617594951) (523874394762500000000) := rfl
  have hInt8 : (523874394762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (523874394762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2194294587703617594951 : Int) * 523874394762500000000 = (2194294587703617594951 : Int) * 523874394762500000000 := rfl
  have hBridge11 : q11EdgeS003G029082P03AtanArgument = q11EdgeS003G029082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P03AtanMagnitude = q11EdgeS003G029082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P03AtanMagnitude = N3.frac (2194294587703617594951) (523874394762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523874394762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523874394762499999999 rfl
  have hInt5 : (1 : Int) * 523874394762500000000 < (2194294587703617594951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1670420192941117594950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (523874394762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 523874394762500000000 * (2194294587703617594951 : Int) = (523874394762500000000 : Int) * 1 * (2194294587703617594951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P03AtanMagnitude) = N3.frac (523874394762500000000) (2194294587703617594951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P03AtanReduced = N3.frac (523874394762500000000) (2194294587703617594951) := rfl
  have hInt14 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523874394762500000000 : Int) * 2194294587703617594951 = (523874394762500000000 : Int) * 2194294587703617594951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P03AtanMagnitude) = q11EdgeS003G029082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P03AtanIndex_exact : atIdx q11EdgeS003G029082P03AtanReduced = q11EdgeS003G029082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P03AtanReduced = N3.frac (523874394762500000000) (2194294587703617594951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2194294587703617594951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2194294587703617594950 rfl
  have hInt12 : (1 : Int) * 2194294587703617594951 ≤ (523874394762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996700570396382405049 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2194294587703617594951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2194294587703617594950 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (523874394762500000000 : Int) * 8 < (3 : Int) * 2194294587703617594951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2391888605010852784852 rfl
  have hBridge25 : q11EdgeS003G029082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P03AtanIndex]
theorem q11EdgeS003G029082P03AtanRatio_exact : (q11EdgeS003G029082P03AtanReduced - (q11EdgeS003G029082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P03AtanReduced * ((q11EdgeS003G029082P03AtanIndex : Rat) / 4)) = q11EdgeS003G029082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P03AtanReduced = N3.frac (523874394762500000000) (2194294587703617594951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8777178350814470379804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((523874394762500000000 : Int) * 4 - (1 : Int) * 2194294587703617594951) * (8777178350814470379804 : Int) = (-98797008653617594951 : Int) * 2194294587703617594951 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P03AtanReduced - ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-98797008653617594951) (8777178350814470379804) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523874394762500000000 : Int) * (1 : Int) * (2194294587703617594951 : Int) = (130968598690625000000 : Int) * 2194294587703617594951 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P03AtanReduced * ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (130968598690625000000) (2194294587703617594951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2194294587703617594951 + (130968598690625000000 : Int) * 1) * (2194294587703617594951 : Int) = (2325263186394242594951 : Int) * 1 * 2194294587703617594951 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P03AtanReduced * ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2325263186394242594951) (2194294587703617594951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8777178350814470379804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2194294587703617594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9301052745576970379804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2325263186394242594951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-98797008653617594951 : Int) * 2194294587703617594951 * (9301052745576970379804 : Int) = (-98797008653617594951 : Int) * 8777178350814470379804 * (2325263186394242594951 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P03AtanReduced - ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P03AtanReduced * ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-98797008653617594951) (9301052745576970379804) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P03AtanRatio = N3.frac (-98797008653617594951) (9301052745576970379804) := rfl
  have hInt35 : (9301052745576970379804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9301052745576970379804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-98797008653617594951 : Int) * 9301052745576970379804 = (-98797008653617594951 : Int) * 9301052745576970379804 := rfl
  have hBridge38 : ((q11EdgeS003G029082P03AtanReduced - ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P03AtanReduced * ((q11EdgeS003G029082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P03AtanDown_exact : rdn q11EdgeS003G029082P03AtanRatio = q11EdgeS003G029082P03AtanDown := by
  have hBridge1 : q11EdgeS003G029082P03AtanRatio = N3.frac (-98797008653617594951) (9301052745576970379804) := rfl
  have hInt2 : 0 < (9301052745576970379804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-11679157487 : Int) * 9301052745576970379804 ≤ (-98797008653617594951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6348539770456871233572 rfl
  have hInt4 : (-98797008653617594951 : Int) * 1099511627776 < ((-11679157487 : Int)+1) * 9301052745576970379804 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2952512975120099146231 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P03AtanRatio) = N3.frac (-11679157487) 1099511627776 := root129_rdn_cert (-11679157487 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11679157487 : Int) * 1099511627776 = (-11679157487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P03AtanRatio) = q11EdgeS003G029082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P03AtanUp_exact : rup q11EdgeS003G029082P03AtanRatio = q11EdgeS003G029082P03AtanUp := by
  have hBridge1 : q11EdgeS003G029082P03AtanRatio = N3.frac (-98797008653617594951) (9301052745576970379804) := rfl
  have hInt2 : 0 < (9301052745576970379804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-11679157486 : Int)-1) * 9301052745576970379804 < (-98797008653617594951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6348539770456871233571 rfl
  have hInt4 : (-98797008653617594951 : Int) * 1099511627776 ≤ (-11679157486 : Int) * 9301052745576970379804 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2952512975120099146232 rfl
  have hBridge5 : (rup q11EdgeS003G029082P03AtanRatio) = N3.frac (-11679157486) 1099511627776 := root129_rup_cert (-11679157486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P03AtanUp = N3.frac (-5839578743) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11679157486 : Int) * 549755813888 = (-5839578743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P03AtanRatio) = q11EdgeS003G029082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P03AtanH0 : Rat := ((8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G029082P03AtanH1 : Rat := ((2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G029082P03AtanH2 : Rat := ((1224326344915362402676620128469252955914119681797363409428054928160808431013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G029082P03AtanH3 : Rat := ((144675965908659600020002209810710121469547353095679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G029082P03AtanH4 : Rat := ((13296956391284465588371415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P03AtanP1 : Rat := ((136402719606148155169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082P03AtanP2 : Rat := ((18605701915953474331186595036782101418561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082P03AtanP3 : Rat := ((2537868341517375268250085214853734348273639940458808044691809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082P03AtanP4 : Rat := ((346172143785314785605232664296604204318851515282054914696697764355307128515310721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082P03AtanP5 : Rat := ((47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082P03AtanP6 : Rat := ((6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082P03AtanH6_exact : hsum (-q11EdgeS003G029082P03AtanDown ^ 2) 6 0 = q11EdgeS003G029082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge8 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (-136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P03AtanH5_exact : hsum (-q11EdgeS003G029082P03AtanDown ^ 2) 5 1 = q11EdgeS003G029082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge8 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (-136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-136402719606148155169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH6)) = q11EdgeS003G029082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P03AtanDown ^ 2) 5 0 q11EdgeS003G029082P03AtanH6 q11EdgeS003G029082P03AtanH5 q11EdgeS003G029082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b651ae32b4d888b6 : q11EdgeS003G029082P03AtanH4 = N3.frac (13296956391284465588371415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanH4_exact : hsum (-q11EdgeS003G029082P03AtanDown ^ 2) 4 2 = q11EdgeS003G029082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge8 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (-136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P03AtanH4 = N3.frac (13296956391284465588371415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b651ae32b4d888b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-136402719606148155169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-136402719606148155169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH5) = N3.frac (-136402719606148155169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-136402719606148155169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296956391284465588371415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH5)) = N3.frac (13296956391284465588371415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296956391284465588371415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296956391284465588371415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH5)) = q11EdgeS003G029082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P03AtanDown ^ 2) 4 1 q11EdgeS003G029082P03AtanH5 q11EdgeS003G029082P03AtanH4 q11EdgeS003G029082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0101e1cde018da2 : q11EdgeS003G029082P03AtanH3 = N3.frac (144675965908659600020002209810710121469547353095679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanH3_exact : hsum (-q11EdgeS003G029082P03AtanDown ^ 2) 3 3 = q11EdgeS003G029082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge8 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (-136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P03AtanH3 = N3.frac (144675965908659600020002209810710121469547353095679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0101e1cde018da2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P03AtanH4 = N3.frac (13296956391284465588371415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b651ae32b4d888b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-136402719606148155169 : Int) * (13296956391284465588371415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1813741014255554594655518314556782341424094135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH4) = N3.frac (-1813741014255554594655518314556782341424094135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1813741014255554594655518314556782341424094135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144675965908659600020002209810710121469547353095679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH4)) = N3.frac (144675965908659600020002209810710121469547353095679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144675965908659600020002209810710121469547353095679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144675965908659600020002209810710121469547353095679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH4)) = q11EdgeS003G029082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P03AtanDown ^ 2) 3 2 q11EdgeS003G029082P03AtanH4 q11EdgeS003G029082P03AtanH3 q11EdgeS003G029082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b4f0c90b4d5b957 : q11EdgeS003G029082P03AtanH2 = N3.frac (1224326344915362402676620128469252955914119681797363409428054928160808431013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanH2_exact : hsum (-q11EdgeS003G029082P03AtanDown ^ 2) 2 4 = q11EdgeS003G029082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge8 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (-136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P03AtanH2 = N3.frac (1224326344915362402676620128469252955914119681797363409428054928160808431013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b4f0c90b4d5b957
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P03AtanH3 = N3.frac (144675965908659600020002209810710121469547353095679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0101e1cde018da2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-136402719606148155169 : Int) * (144675965908659600020002209810710121469547353095679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-19734195211587544921007909117915110865331747488105710043633866995414751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH3) = N3.frac (-19734195211587544921007909117915110865331747488105710043633866995414751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-19734195211587544921007909117915110865331747488105710043633866995414751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224326344915362402676620128469252955914119681797363409428054928160808431013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH3)) = N3.frac (1224326344915362402676620128469252955914119681797363409428054928160808431013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224326344915362402676620128469252955914119681797363409428054928160808431013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224326344915362402676620128469252955914119681797363409428054928160808431013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH3)) = q11EdgeS003G029082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P03AtanDown ^ 2) 2 3 q11EdgeS003G029082P03AtanH3 q11EdgeS003G029082P03AtanH2 q11EdgeS003G029082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3474968859a67526 : q11EdgeS003G029082P03AtanH1 = N3.frac (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanH1_exact : hsum (-q11EdgeS003G029082P03AtanDown ^ 2) 1 5 = q11EdgeS003G029082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge8 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (-136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P03AtanH1 = N3.frac (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3474968859a67526
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P03AtanH2 = N3.frac (1224326344915362402676620128469252955914119681797363409428054928160808431013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b4f0c90b4d5b957
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-136402719606148155169 : Int) * (1224326344915362402676620128469252955914119681797363409428054928160808431013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-167001443131910411890715567082832009645322510255518909197242067795563455364969980973151355856197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH2) = N3.frac (-167001443131910411890715567082832009645322510255518909197242067795563455364969980973151355856197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-167001443131910411890715567082832009645322510255518909197242067795563455364969980973151355856197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH2)) = N3.frac (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH2)) = q11EdgeS003G029082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P03AtanDown ^ 2) 1 4 q11EdgeS003G029082P03AtanH2 q11EdgeS003G029082P03AtanH1 q11EdgeS003G029082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27c03fabb36cbb51 : q11EdgeS003G029082P03AtanH0 = N3.frac (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanH0_exact : hsum (-q11EdgeS003G029082P03AtanDown ^ 2) 0 6 = q11EdgeS003G029082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge8 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (-136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P03AtanH0 = N3.frac (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27c03fabb36cbb51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P03AtanH1 = N3.frac (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3474968859a67526
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-136402719606148155169 : Int) * (2466898025045519234754359355058749860356478400811678430379635814966868219821274865295548059055889083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-336491599607244609258684954529159437642831838602000496207028760156347573646558595974872412346961281829122508525537120027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH1) = N3.frac (-336491599607244609258684954529159437642831838602000496207028760156347573646558595974872412346961281829122508525537120027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-336491599607244609258684954529159437642831838602000496207028760156347573646558595974872412346961281829122508525537120027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH1)) = N3.frac (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P03AtanDown ^ 2)) * q11EdgeS003G029082P03AtanH1)) = q11EdgeS003G029082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P03AtanDown ^ 2) 0 5 q11EdgeS003G029082P03AtanH1 q11EdgeS003G029082P03AtanH0 q11EdgeS003G029082P03AtanH1_exact hBridge33
theorem q11EdgeS003G029082P03AtanP0_exact : (q11EdgeS003G029082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eed4c29e4e4a5398 : q11EdgeS003G029082P03AtanP1 = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanP1_exact : (q11EdgeS003G029082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P03AtanP1 = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eed4c29e4e4a5398
  have hBridge2 : q11EdgeS003G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge10 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (136402719606148155169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03AtanP0 * (q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136402719606148155169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (136402719606148155169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P03AtanP0 * (q11EdgeS003G029082P03AtanDown ^ 2)) = q11EdgeS003G029082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03AtanDown ^ 2) 0 q11EdgeS003G029082P03AtanP0 q11EdgeS003G029082P03AtanP1 q11EdgeS003G029082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7f980c659746ce7 : q11EdgeS003G029082P03AtanP2 = N3.frac (18605701915953474331186595036782101418561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanP2_exact : (q11EdgeS003G029082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P03AtanP2 = N3.frac (18605701915953474331186595036782101418561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7f980c659746ce7
  have hBridge2 : q11EdgeS003G029082P03AtanP1 = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eed4c29e4e4a5398
  have hBridge3 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge10 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136402719606148155169 : Int) * (136402719606148155169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18605701915953474331186595036782101418561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03AtanP1 * (q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (18605701915953474331186595036782101418561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18605701915953474331186595036782101418561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18605701915953474331186595036782101418561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P03AtanP1 * (q11EdgeS003G029082P03AtanDown ^ 2)) = q11EdgeS003G029082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03AtanDown ^ 2) 1 q11EdgeS003G029082P03AtanP1 q11EdgeS003G029082P03AtanP2 q11EdgeS003G029082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c2b806c3773cd9a8 : q11EdgeS003G029082P03AtanP3 = N3.frac (2537868341517375268250085214853734348273639940458808044691809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanP3_exact : (q11EdgeS003G029082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P03AtanP3 = N3.frac (2537868341517375268250085214853734348273639940458808044691809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2b806c3773cd9a8
  have hBridge2 : q11EdgeS003G029082P03AtanP2 = N3.frac (18605701915953474331186595036782101418561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7f980c659746ce7
  have hBridge3 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge10 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18605701915953474331186595036782101418561 : Int) * (136402719606148155169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2537868341517375268250085214853734348273639940458808044691809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03AtanP2 * (q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (2537868341517375268250085214853734348273639940458808044691809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2537868341517375268250085214853734348273639940458808044691809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2537868341517375268250085214853734348273639940458808044691809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P03AtanP2 * (q11EdgeS003G029082P03AtanDown ^ 2)) = q11EdgeS003G029082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03AtanDown ^ 2) 2 q11EdgeS003G029082P03AtanP2 q11EdgeS003G029082P03AtanP3 q11EdgeS003G029082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_96ce407a9c0782fd : q11EdgeS003G029082P03AtanP4 = N3.frac (346172143785314785605232664296604204318851515282054914696697764355307128515310721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanP4_exact : (q11EdgeS003G029082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P03AtanP4 = N3.frac (346172143785314785605232664296604204318851515282054914696697764355307128515310721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96ce407a9c0782fd
  have hBridge2 : q11EdgeS003G029082P03AtanP3 = N3.frac (2537868341517375268250085214853734348273639940458808044691809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2b806c3773cd9a8
  have hBridge3 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge10 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2537868341517375268250085214853734348273639940458808044691809 : Int) * (136402719606148155169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (346172143785314785605232664296604204318851515282054914696697764355307128515310721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03AtanP3 * (q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (346172143785314785605232664296604204318851515282054914696697764355307128515310721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346172143785314785605232664296604204318851515282054914696697764355307128515310721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (346172143785314785605232664296604204318851515282054914696697764355307128515310721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P03AtanP3 * (q11EdgeS003G029082P03AtanDown ^ 2)) = q11EdgeS003G029082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03AtanDown ^ 2) 3 q11EdgeS003G029082P03AtanP3 q11EdgeS003G029082P03AtanP4 q11EdgeS003G029082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_191532f3d36424de : q11EdgeS003G029082P03AtanP5 = N3.frac (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanP5_exact : (q11EdgeS003G029082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P03AtanP5 = N3.frac (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_191532f3d36424de
  have hBridge2 : q11EdgeS003G029082P03AtanP4 = N3.frac (346172143785314785605232664296604204318851515282054914696697764355307128515310721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96ce407a9c0782fd
  have hBridge3 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge10 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346172143785314785605232664296604204318851515282054914696697764355307128515310721 : Int) * (136402719606148155169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03AtanP4 * (q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P03AtanP4 * (q11EdgeS003G029082P03AtanDown ^ 2)) = q11EdgeS003G029082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03AtanDown ^ 2) 4 q11EdgeS003G029082P03AtanP4 q11EdgeS003G029082P03AtanP5 q11EdgeS003G029082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_42773a4c2011591e : q11EdgeS003G029082P03AtanP6 = N3.frac (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanP6_exact : (q11EdgeS003G029082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P03AtanP6 = N3.frac (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42773a4c2011591e
  have hBridge2 : q11EdgeS003G029082P03AtanP5 = N3.frac (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_191532f3d36424de
  have hBridge3 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11679157487 : Int) * (-11679157487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136402719606148155169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P03AtanDown ^ 2) = (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanDown) := pow_two q11EdgeS003G029082P03AtanDown
  have hBridge10 : (q11EdgeS003G029082P03AtanDown ^ 2) = N3.frac (136402719606148155169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47218821864207495353822161726221572512328221120983330509000432614038189449906918058200786504957266849 : Int) * (136402719606148155169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P03AtanP5 * (q11EdgeS003G029082P03AtanDown ^ 2)) = N3.frac (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P03AtanP5 * (q11EdgeS003G029082P03AtanDown ^ 2)) = q11EdgeS003G029082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P03AtanDown ^ 2) 5 q11EdgeS003G029082P03AtanP5 q11EdgeS003G029082P03AtanP6 q11EdgeS003G029082P03AtanP5_exact hBridge19
def q11EdgeS003G029082P03AtanSeries : QI := ⟨((-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983 : Rat) / (45045 * 2 ^ 520)), ((-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G029082P03AtanShifted : QI := ⟨((3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G029082P03AtanPositive : QI := ⟨((19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G029082P03AtanValue : QI := ⟨((1469430655777 : Rat) / 1099511627776), ((1469430655779 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f97d1ee47f62ed5b : q11EdgeS003G029082P03AtanSeries.lo = N3.frac (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb864fd24b4747d6 : q11EdgeS003G029082P03AtanSeries.hi = N3.frac (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanSeries_exact : atser q11EdgeS003G029082P03AtanRatio = q11EdgeS003G029082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P03AtanRatio q11EdgeS003G029082P03AtanDown q11EdgeS003G029082P03AtanUp q11EdgeS003G029082P03AtanH0 q11EdgeS003G029082P03AtanP6 q11EdgeS003G029082P03AtanSeries
    q11EdgeS003G029082P03AtanDown_exact q11EdgeS003G029082P03AtanUp_exact q11EdgeS003G029082P03AtanH0_exact q11EdgeS003G029082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P03AtanDown = N3.frac (-11679157487) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P03AtanUp = N3.frac (-5839578743) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082P03AtanH0 = N3.frac (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27c03fabb36cbb51
  have hBridge7 : q11EdgeS003G029082P03AtanP6 = N3.frac (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42773a4c2011591e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11679157487 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11679157486 rfl
  have hBridge11 : q11EdgeS003G029082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11679157487 : Int) * (8947159335971531018548501246035906985114787740314657471462027641653187662714708180795746276703330624643575368377044527427813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-104495282946093854914133464200269092136038970791711743543666228967214779748410514794760789745312077542642399970029542631440919050985931 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanH0) = N3.frac (-104495282946093854914133464200269092136038970791711743543666228967214779748410514794760789745312077542642399970029542631440919050985931) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G029082P03AtanDown) = N3.frac (11679157487) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11679157487) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11679157487 : Int) * (6440775718876152908684224642855798330393997012613265976602859923963092590026566666422784846963536688376841004701791692481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (75222833959200228469216189556399198131783149869717858766163658306565803534482997611056299152804338730055568497471532647553872755247 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G029082P03AtanDown) * q11EdgeS003G029082P03AtanP6) = N3.frac (75222833959200228469216189556399198131783149869717858766163658306565803534482997611056299152804338730055568497471532647553872755247) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (75222833959200228469216189556399198131783149869717858766163658306565803534482997611056299152804338730055568497471532647553872755247 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (75222833959200228469216189556399198131783149869717858766163658306565803534482997611056299152804338730055568497471532647553872755247 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G029082P03AtanDown) * q11EdgeS003G029082P03AtanP6) / (13 : Rat)) = N3.frac (75222833959200228469216189556399198131783149869717858766163658306565803534482997611056299152804338730055568497471532647553872755247) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-104495282946093854914133464200269092136038970791711743543666228967214779748410514794760789745312077542642399970029542631440919050985931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (75222833959200228469216189556399198131783149869717858766163658306565803534482997611056299152804338730055568497471532647553872755247 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanH0) - (((-q11EdgeS003G029082P03AtanDown) * q11EdgeS003G029082P03AtanP6) / (13 : Rat))) = N3.frac (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-104495282946093854914133464200269092136038970791711743543666228967214779748410514794760789745312077542642399970029542631440919050985931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (75222833959200228469216189556399198131783149869717858766163658306565803534482997611056299152804338730055568497471532647553872755247 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1642251592559098246970165562367083789868694179110742571308690854726163287115472486185626936947505331334109162861308205814026952934338168796935731628531355597273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanH0) + (((-q11EdgeS003G029082P03AtanDown) * q11EdgeS003G029082P03AtanP6) / (13 : Rat))) = N3.frac (-1642251592559098246970165562367083789868694179110742571308690854726163287115472486185626936947505331334109162861308205814026952934338168796935731628531355597273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5839578743 : Int) * 1099511627776 - (-11679157487 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G029082P03AtanUp - q11EdgeS003G029082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1642251592559098246970165562367083789868694179110742571308690854726163287115472486185626936947505331334109162861308205814026952934338168796935731628531355597273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanH0) + (((-q11EdgeS003G029082P03AtanDown) * q11EdgeS003G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P03AtanUp - q11EdgeS003G029082P03AtanDown)) = N3.frac (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G029082P03AtanSeries.lo = N3.frac (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f97d1ee47f62ed5b
  have hBridge53 : q11EdgeS003G029082P03AtanSeries.hi = N3.frac (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb864fd24b4747d6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanH0) - (((-q11EdgeS003G029082P03AtanDown) * q11EdgeS003G029082P03AtanP6) / (13 : Rat))) = q11EdgeS003G029082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G029082P03AtanDown * q11EdgeS003G029082P03AtanH0) + (((-q11EdgeS003G029082P03AtanDown) * q11EdgeS003G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P03AtanUp - q11EdgeS003G029082P03AtanDown)) = q11EdgeS003G029082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_12d344dc72b02381 : q11EdgeS003G029082P03AtanShifted.lo = N3.frac (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7eae83c92230d583 : q11EdgeS003G029082P03AtanShifted.hi = N3.frac (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanShifted_exact : atanS q11EdgeS003G029082P03AtanReduced = q11EdgeS003G029082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P03AtanReduced q11EdgeS003G029082P03AtanRatio q11EdgeS003G029082P03AtanIndex q11EdgeS003G029082P03AtanSeries q11EdgeS003G029082P03AtanShifted
    q11EdgeS003G029082P03AtanIndex_exact q11EdgeS003G029082P03AtanRatio_exact q11EdgeS003G029082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P03AtanSeries.lo = N3.frac (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f97d1ee47f62ed5b
  have hBridge9 : q11EdgeS003G029082P03AtanSeries.hi = N3.frac (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb864fd24b4747d6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1642251592559098246970166083661323127126277470778936197155133907983391884260233735699779001448523825301282607481461334748094352219427856274656979176869549458983 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P03AtanSeries.lo) = N3.frac (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1642251592418479083521181692304499742652661002868296967972347229235712561869147616210490594589186142921614167020413801701663191606012714732462190816909514619353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P03AtanSeries.hi) = N3.frac (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P03AtanShifted.lo = N3.frac (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12d344dc72b02381
  have hBridge21 : q11EdgeS003G029082P03AtanShifted.hi = N3.frac (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae83c92230d583
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P03AtanSeries.lo) = q11EdgeS003G029082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P03AtanSeries.hi) = q11EdgeS003G029082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6ea4676adf3c65ac : q11EdgeS003G029082P03AtanPositive.lo = N3.frac (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2e3346e6345c15b : q11EdgeS003G029082P03AtanPositive.hi = N3.frac (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P03AtanPositive_exact : atanP q11EdgeS003G029082P03AtanMagnitude = q11EdgeS003G029082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P03AtanMagnitude q11EdgeS003G029082P03AtanReduced q11EdgeS003G029082P03AtanShifted q11EdgeS003G029082P03AtanPositive
    q11EdgeS003G029082P03AtanReduced_exact q11EdgeS003G029082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P03AtanMagnitude = N3.frac (2194294587703617594951) (523874394762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523874394762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523874394762499999999 rfl
  have hInt7 : (1 : Int) * 523874394762500000000 < (2194294587703617594951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1670420192941117594950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P03AtanShifted.lo = N3.frac (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12d344dc72b02381
  have hBridge24 : q11EdgeS003G029082P03AtanShifted.hi = N3.frac (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae83c92230d583
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3455590129935823121691477630538138816779783503615552277035031304027350347325216035731006982554136826670072050186296485487609152853312539373202444289020129114233411675311441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P03AtanShifted.hi) = N3.frac (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3455590129922412633204404762004297998461895607134490285662475724666137186375770337373586900504243914830822521351510761469952495352087602240130835906851619529790567560590784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P03AtanShifted.lo) = N3.frac (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P03AtanPositive.lo = N3.frac (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ea4676adf3c65ac
  have hBridge46 : q11EdgeS003G029082P03AtanPositive.hi = N3.frac (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2e3346e6345c15b
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P03AtanShifted.hi) = q11EdgeS003G029082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P03AtanShifted.lo) = q11EdgeS003G029082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P03AtanValue_exact : atanI q11EdgeS003G029082P03AtanArgument = q11EdgeS003G029082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P03AtanArgument q11EdgeS003G029082P03AtanMagnitude q11EdgeS003G029082P03AtanPositive q11EdgeS003G029082P03AtanValue
    q11EdgeS003G029082P03AtanMagnitude_exact q11EdgeS003G029082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P03AtanArgument = N3.frac (2194294587703617594951) (523874394762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523874394762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523874394762499999999 rfl
  have hInt7 : (0 : Int) * 523874394762500000000 ≤ (2194294587703617594951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194294587703617594951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P03AtanPositive.lo = N3.frac (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ea4676adf3c65ac
  have hBridge10 : q11EdgeS003G029082P03AtanPositive.hi = N3.frac (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2e3346e6345c15b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1469430655777 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9706286514699502438310183150082022374814995169708879453925338088322279980170413008409193756450871571745123894544876325856326272038896896672965611726757494472957197164899991552 rfl
  have hInt13 : (19705782848524673808281490997327259640149649310316374280852751022645266806859485616877598965145750524816604775811556608922620062606419556033901327689594815029251508056834570377 : Int) * 1099511627776 < ((1469430655777 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5038701478568668615164229839277898006344868926692105890302147879266754705734443524062496374431163704141045174107718014004692860072043856335752740799586697527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P03AtanPositive.lo) = N3.frac (1469430655777) 1099511627776 := root129_rdn_cert (1469430655777 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1469430655779 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9706286628185557350084051276175184103322204697624750303740018889581976647473689866985606415835022873455160276839927008045237969364753536500647416915577587613317128443444330495 rfl
  have hInt17 : (19705782848538084296842288805827441313734909271744235874131105922488484894530068745072964220625167719318212755300752509319707565450907464866278031732318028378737943934186948471 : Int) * 1099511627776 ≤ (1469430655779 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5038701365082613703390361713184736277837659398776235040487467078007058038431166665486083715047012402431008791812667331815781162746187216508070935610766604386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G029082P03AtanPositive.hi) = N3.frac (1469430655779) 1099511627776 := root129_rup_cert (1469430655779 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P03AtanValue.lo = N3.frac (1469430655777) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G029082P03AtanValue.hi = N3.frac (1469430655779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1469430655777 : Int) * 1099511627776 = (1469430655777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P03AtanPositive.lo) = q11EdgeS003G029082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1469430655779 : Int) * 1099511627776 = (1469430655779 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P03AtanPositive.hi) = q11EdgeS003G029082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P03 : EV := ⟨⟨((-57635322361 : Rat) / 274877906944), ((-115270644711 : Rat) / 549755813888)⟩, ⟨((1225930746219 : Rat) / 2199023255552), ((1225930746243 : Rat) / 2199023255552)⟩, ⟨((1469430655777 : Rat) / 1099511627776), ((1469430655779 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G029082P03AtU_exact : edge q11EdgeS003G029082P03U q11EdgeS003G029082Y = q11EdgeS003G029082P03 := by
  refine q11Edge082_exact q11EdgeS003G029082P03U q11EdgeS003G029082Y q11EdgeS003G029082P03LogArgument q11EdgeS003G029082P03AtanArgument q11EdgeS003G029082P03LogValue q11EdgeS003G029082P03AtanValue q11EdgeS003G029082P03
    q11EdgeS003G029082P03LogArgument_exact q11EdgeS003G029082P03AtanArgument_exact q11EdgeS003G029082P03LogValue_exact q11EdgeS003G029082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P03U = N3.frac (2194294587703617594951) (1291867146925157901250) := rfl
  have hBridge5 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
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
  have hInt17 : 0 < (1291867146925157901250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291867146925157901249 rfl
  have hInt18 : (0 : Int) * 1291867146925157901250 ≤ (2194294587703617594951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194294587703617594951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P03LogValue.lo = N3.frac (1225930746219) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G029082P03LogValue.hi = N3.frac (1225930746243) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1225930746219 : Int) * (2199023255552 : Int) = (1225930746219 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.lo) = N3.frac (1225930746219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1225930746243 : Int) * (2199023255552 : Int) = (1225930746243 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.hi) = N3.frac (1225930746243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P03AtanValue.lo = N3.frac (1469430655777) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G029082P03AtanValue.hi = N3.frac (1469430655779) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1225930746219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-973092509333 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.lo) - (1 : Rat)) = N3.frac (-973092509333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2194294587703617594951 : Int) * (-973092509333 : Int) * (2840845899172034634498430730240000 : Int) = (-2135251626564333891552718981177683 : Int) * 1291867146925157901250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2135251626564333891552718981177683) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (1469430655777 : Int) * (8877643434912608232807596032 : Int) = (4811231846503995932299765625 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.lo) = N3.frac (4811231846503995932299765625) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2135251626564333891552718981177683 : Int) * 8877643434912608232807596032 + (4811231846503995932299765625 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (-595657435683055193216793981177683 : Int) * 2840845899172034634498430730240000 * 8877643434912608232807596032 := rfl
  have hBridge57 : ((q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.lo)) = N3.frac (-595657435683055193216793981177683) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1225930746243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-973092509309 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.hi) - (1 : Rat)) = N3.frac (-973092509309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1291867146925157901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2194294587703617594951 : Int) * (-973092509309 : Int) * (2840845899172034634498430730240000 : Int) = (-2135251626511670821447832158898859 : Int) * 1291867146925157901250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2135251626511670821447832158898859) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (1469430655779 : Int) * (8877643434912608232807596032 : Int) = (4811231846510544362234296875 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.hi) = N3.frac (4811231846510544362234296875) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2135251626511670821447832158898859 : Int) * 8877643434912608232807596032 + (4811231846510544362234296875 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (-595657435628296625532857158898859 : Int) * 2840845899172034634498430730240000 * 8877643434912608232807596032 := rfl
  have hBridge77 : ((q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.hi)) = N3.frac (-595657435628296625532857158898859) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-230541289444 : Int) * 2840845899172034634498430730240000 ≤ (-595657435683055193216793981177683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066434707648122839330382772436992 rfl
  have hInt80 : (-595657435683055193216793981177683 : Int) * 1099511627776 < ((-230541289444 : Int)+1) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774411191523911795168047957803007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.lo))) = N3.frac (-230541289444) 1099511627776 := root129_rdn_cert (-230541289444 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-230541289422 : Int)-1) * 2840845899172034634498430730240000 < (-595657435628296625532857158898859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616352713883041266597935412412415 rfl
  have hInt84 : (-595657435628296625532857158898859 : Int) * 1099511627776 ≤ (-230541289422 : Int) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224493185288993367900495317827584 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.hi))) = N3.frac (-230541289422) 1099511627776 := root129_rup_cert (-230541289422 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P03.g.lo = N3.frac (-57635322361) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-230541289444 : Int) * 274877906944 = (-57635322361 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.lo))) = q11EdgeS003G029082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P03.g.hi = N3.frac (-115270644711) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-230541289422 : Int) * 549755813888 = (-115270644711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P03AtanValue.hi))) = q11EdgeS003G029082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P03.l.lo = N3.frac (1225930746219) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1225930746219 : Int) * 2199023255552 = (1225930746219 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.lo) = q11EdgeS003G029082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P03.l.hi = N3.frac (1225930746243) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1225930746243 : Int) * 2199023255552 = (1225930746243 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P03LogValue.hi) = q11EdgeS003G029082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P03.a.lo = N3.frac (1469430655777) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1469430655777 : Int) * 1099511627776 = (1469430655777 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G029082P03AtanValue.lo = q11EdgeS003G029082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P03.a.hi = N3.frac (1469430655779) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1469430655779 : Int) * 1099511627776 = (1469430655779 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G029082P03AtanValue.hi = q11EdgeS003G029082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P03_exact : edge (q11EdgeS003G029082X - pinnedEdge 3) q11EdgeS003G029082Y = q11EdgeS003G029082P03 := by
  rw [q11EdgeS003G029082P03U_exact]
  exact q11EdgeS003G029082P03AtU_exact

end Li2Lean.P0.Q11Data
end
