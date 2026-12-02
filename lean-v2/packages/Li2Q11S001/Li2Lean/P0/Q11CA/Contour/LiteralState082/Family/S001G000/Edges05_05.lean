/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082P05U : Rat := ((956506331580010803533 : Rat) / 625603461197804522500)
def q11EdgeS001G000082P05LogArgument : Rat := ((916882244144778757868242117060996325282089 : Rat) / 391379690662672908794031374121453006250000)
def q11EdgeS001G000082P05AtanArgument : Rat := ((956506331580010803533 : Rat) / 44473382962500000000)
theorem q11EdgeS001G000082P05U_exact : q11EdgeS001G000082X - pinnedEdge 5 = q11EdgeS001G000082P05U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (28 : Int) * 1251206922395609045000) * (625603461197804522500 : Int) = (956506331580010803533 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 5) = N3.frac (956506331580010803533) (625603461197804522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P05U = N3.frac (956506331580010803533) (625603461197804522500) := rfl
  have hInt9 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (956506331580010803533 : Int) * 625603461197804522500 = (956506331580010803533 : Int) * 625603461197804522500 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 5) = q11EdgeS001G000082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P05LogArgument_exact : q11EdgeS001G000082P05U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P05LogArgument := by
  have hBridge1 : q11EdgeS001G000082P05U = N3.frac (956506331580010803533) (625603461197804522500) := rfl
  have hInt2 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956506331580010803533 : Int) * (956506331580010803533 : Int) * (391379690662672908794031374121453006250000 : Int) = (914904362352649572591835867060996325282089 : Int) * 625603461197804522500 * 625603461197804522500 := rfl
  have hBridge6 : (q11EdgeS001G000082P05U * q11EdgeS001G000082P05U) = N3.frac (914904362352649572591835867060996325282089) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05U ^ 2) = (q11EdgeS001G000082P05U * q11EdgeS001G000082P05U) := pow_two q11EdgeS001G000082P05U
  have hBridge8 : (q11EdgeS001G000082P05U ^ 2) = N3.frac (914904362352649572591835867060996325282089) (391379690662672908794031374121453006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((914904362352649572591835867060996325282089 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 391379690662672908794031374121453006250000) * (391379690662672908794031374121453006250000 : Int) = (916882244144778757868242117060996325282089 : Int) * 391379690662672908794031374121453006250000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P05U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (916882244144778757868242117060996325282089) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P05LogArgument = N3.frac (916882244144778757868242117060996325282089) (391379690662672908794031374121453006250000) := rfl
  have hInt23 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916882244144778757868242117060996325282089 : Int) * 391379690662672908794031374121453006250000 = (916882244144778757868242117060996325282089 : Int) * 391379690662672908794031374121453006250000 := rfl
  have hBridge26 : ((q11EdgeS001G000082P05U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P05AtanArgument_exact : q11EdgeS001G000082P05U / q11EdgeS001G000082Y = q11EdgeS001G000082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P05U = N3.frac (956506331580010803533) (625603461197804522500) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (956506331580010803533 : Int) * 250241384479121809 * (44473382962500000000 : Int) = (956506331580010803533 : Int) * 625603461197804522500 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P05U / q11EdgeS001G000082Y) = N3.frac (956506331580010803533) (44473382962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P05AtanArgument = N3.frac (956506331580010803533) (44473382962500000000) := rfl
  have hInt10 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956506331580010803533 : Int) * 44473382962500000000 = (956506331580010803533 : Int) * 44473382962500000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P05U / q11EdgeS001G000082Y) = q11EdgeS001G000082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P05LogK : Int := 1
def q11EdgeS001G000082P05LogDown : Rat := ((321977197843 : Rat) / 274877906944)
def q11EdgeS001G000082P05LogUp : Rat := ((1287908791373 : Rat) / 1099511627776)
def q11EdgeS001G000082P05LogY : Rat := ((47099290899 : Rat) / 596855104787)
theorem q11EdgeS001G000082P05LogK_exact : logRed q11EdgeS001G000082P05LogArgument = q11EdgeS001G000082P05LogK := by
  have hBridge1 : q11EdgeS001G000082P05LogArgument = N3.frac (916882244144778757868242117060996325282089) (391379690662672908794031374121453006250000) := rfl
  have hInt2 : (391379690662672908794031374121453006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-134159271885139747946243411620949078139191 : Int) * 916882244144778757868242117060996325282089 + (314293912570175508676623395199367402769805 : Int) * 391379690662672908794031374121453006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P05LogArgument.num = (916882244144778757868242117060996325282089 : Int) ∧ q11EdgeS001G000082P05LogArgument.den = (391379690662672908794031374121453006250000 : Nat) := N3.canonical hInt2 (-134159271885139747946243411620949078139191) (314293912570175508676623395199367402769805) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916882244144778757868242117060996325282089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916882244144778757868242117060996325282089 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916882244144778757868242117060996325282089 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391379690662672908794031374121453006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391379690662672908794031374121453006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391379690662672908794031374121453006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782759381325345817588062748242906012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916882244144778757868242117060996325282089 : Int) * 1 * (782759381325345817588062748242906012500000 : Int) = (916882244144778757868242117060996325282089 : Int) * 391379690662672908794031374121453006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P05LogArgument / pow2z (1 : Int)) = N3.frac (916882244144778757868242117060996325282089) (782759381325345817588062748242906012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (782759381325345817588062748242906012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782759381325345817588062748242906012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916882244144778757868242117060996325282089 : Int) * 3 ≤ (4 : Int) * 782759381325345817588062748242906012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380390792867046996747524641788635074153733 rfl
  have hBridge42 : (q11EdgeS001G000082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (782759381325345817588062748242906012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782759381325345817588062748242906012499999 rfl
  have hInt45 : (2 : Int) * 782759381325345817588062748242906012500000 ≤ (916882244144778757868242117060996325282089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185127969783644638428600854697176950846267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G000082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916882244144778757868242117060996325282089 : Int) - (Nat.log2 391379690662672908794031374121453006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G000082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G000082P05LogDown_exact : rdn (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK) = q11EdgeS001G000082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogArgument = N3.frac (916882244144778757868242117060996325282089) (391379690662672908794031374121453006250000) := rfl
  have hInt10 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782759381325345817588062748242906012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916882244144778757868242117060996325282089 : Int) * 1 * (782759381325345817588062748242906012500000 : Int) = (916882244144778757868242117060996325282089 : Int) * 391379690662672908794031374121453006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK) = N3.frac (916882244144778757868242117060996325282089) (782759381325345817588062748242906012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782759381325345817588062748242906012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287908791372 : Int) * 782759381325345817588062748242906012500000 ≤ (916882244144778757868242117060996325282089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716937635321183600998611459397134617704064 rfl
  have hInt18 : (916882244144778757868242117060996325282089 : Int) * 1099511627776 < ((1287908791372 : Int)+1) * 782759381325345817588062748242906012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65821746004162216589451288845771394795935 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK)) = N3.frac (1287908791372) 1099511627776 := root129_rdn_cert (1287908791372 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P05LogDown = N3.frac (321977197843) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287908791372 : Int) * 274877906944 = (321977197843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK)) = q11EdgeS001G000082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P05LogUp_exact : rup (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK) = q11EdgeS001G000082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogArgument = N3.frac (916882244144778757868242117060996325282089) (391379690662672908794031374121453006250000) := rfl
  have hInt10 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782759381325345817588062748242906012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916882244144778757868242117060996325282089 : Int) * 1 * (782759381325345817588062748242906012500000 : Int) = (916882244144778757868242117060996325282089 : Int) * 391379690662672908794031374121453006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK) = N3.frac (916882244144778757868242117060996325282089) (782759381325345817588062748242906012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782759381325345817588062748242906012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287908791373 : Int)-1) * 782759381325345817588062748242906012500000 < (916882244144778757868242117060996325282089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716937635321183600998611459397134617704063 rfl
  have hInt18 : (916882244144778757868242117060996325282089 : Int) * 1099511627776 ≤ (1287908791373 : Int) * 782759381325345817588062748242906012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65821746004162216589451288845771394795936 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK)) = N3.frac (1287908791373) 1099511627776 := root129_rup_cert (1287908791373 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P05LogUp = N3.frac (1287908791373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287908791373 : Int) * 1099511627776 = (1287908791373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P05LogArgument / pow2z q11EdgeS001G000082P05LogK)) = q11EdgeS001G000082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P05LogY_exact : logCoordinate q11EdgeS001G000082P05LogDown = q11EdgeS001G000082P05LogY := by
  have hBridge1 : q11EdgeS001G000082P05LogDown = N3.frac (321977197843) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((321977197843 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (47099290899 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P05LogDown - (1 : Rat)) = N3.frac (47099290899) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((321977197843 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (596855104787 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P05LogDown + (1 : Rat)) = N3.frac (596855104787) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47099290899 : Int) * 274877906944 * (596855104787 : Int) = (47099290899 : Int) * 274877906944 * (596855104787 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P05LogDown - (1 : Rat)) / (q11EdgeS001G000082P05LogDown + (1 : Rat))) = N3.frac (47099290899) (596855104787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P05LogDown = ((q11EdgeS001G000082P05LogDown - (1 : Rat)) / (q11EdgeS001G000082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P05LogDown = N3.frac (47099290899) (596855104787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt23 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47099290899 : Int) * 596855104787 = (47099290899 : Int) * 596855104787 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P05LogDown = q11EdgeS001G000082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P05LogH0 : Rat := ((2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428 : Rat) / 2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865)
def q11EdgeS001G000082P05LogH1 : Rat := ((6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889 : Rat) / 18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755)
def q11EdgeS001G000082P05LogH2 : Rat := ((3496560225633062892906080300429334143932061321561739926654377034389283168 : Rat) / 17405007126376712556275228657646258987205131717109073372984524098244537465)
def q11EdgeS001G000082P05LogH3 : Rat := ((1402740598060418997993773504015021432014439668135 : Rat) / 9771615636408661090477102279055485840577735674397)
def q11EdgeS001G000082P05LogH4 : Rat := ((3938561266042005871522868 : Rat) / 35267365594919774281221531)
def q11EdgeS001G000082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P05LogP1 : Rat := ((2218343203188624228201 : Rat) / 356236016110300750315369)
def q11EdgeS001G000082P05LogP2 : Rat := ((4921046567133165758137197635070422923696401 : Rat) / 126904099174138455720481847779941374552957606161)
def q11EdgeS001G000082P05LogP3 : Rat := ((10916570204774570066102668239544577058501459768177294552666404601 : Rat) / 45207810717861591055260334175704568797935407057426164605154608047388409)
def q11EdgeS001G000082P05LogP4 : Rat := ((24216699315893115282863750593267901681947297877708865744240738738605219117485220352801 : Rat) / 16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921)
def q11EdgeS001G000082P05LogP5 : Rat := ((53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001 : Rat) / 5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849)
def q11EdgeS001G000082P05LogP6 : Rat := ((119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201 : Rat) / 2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281)
theorem q11EdgeS001G000082P05LogH6_exact : hsum (q11EdgeS001G000082P05LogY ^ 2) 6 0 = q11EdgeS001G000082P05LogH6 := by
  have hBridge1 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt2 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge6 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge8 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P05LogH5_exact : hsum (q11EdgeS001G000082P05LogY ^ 2) 5 1 = q11EdgeS001G000082P05LogH5 := by
  have hBridge1 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt2 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge6 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge8 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2218343203188624228201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 356236016110300750315369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH6)) = q11EdgeS001G000082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 5 0 q11EdgeS001G000082P05LogH6 q11EdgeS001G000082P05LogH5 q11EdgeS001G000082P05LogH6_exact hBridge32
theorem q11EdgeS001G000082P05LogH4_exact : hsum (q11EdgeS001G000082P05LogY ^ 2) 4 2 = q11EdgeS001G000082P05LogH4 := by
  have hBridge1 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt2 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge6 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge8 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogH4 = N3.frac (3938561266042005871522868) (35267365594919774281221531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3918596177213308253469059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2218343203188624228201 : Int) * (1 : Int) * (3918596177213308253469059 : Int) = (2218343203188624228201 : Int) * 356236016110300750315369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH5) = N3.frac (2218343203188624228201) (3918596177213308253469059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3918596177213308253469059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35267365594919774281221531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3918596177213308253469059 + (2218343203188624228201 : Int) * 9) * (35267365594919774281221531 : Int) = (3938561266042005871522868 : Int) * 9 * 3918596177213308253469059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH5)) = N3.frac (3938561266042005871522868) (35267365594919774281221531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35267365594919774281221531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35267365594919774281221531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3938561266042005871522868 : Int) * 35267365594919774281221531 = (3938561266042005871522868 : Int) * 35267365594919774281221531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH5)) = q11EdgeS001G000082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 4 1 q11EdgeS001G000082P05LogH5 q11EdgeS001G000082P05LogH4 q11EdgeS001G000082P05LogH5_exact hBridge32
theorem q11EdgeS001G000082P05LogH3_exact : hsum (q11EdgeS001G000082P05LogY ^ 2) 3 3 = q11EdgeS001G000082P05LogH3 := by
  have hBridge1 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt2 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge6 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge8 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogH3 = N3.frac (1402740598060418997993773504015021432014439668135) (9771615636408661090477102279055485840577735674397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P05LogH4 = N3.frac (3938561266042005871522868) (35267365594919774281221531) := rfl
  have hInt19 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35267365594919774281221531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1395945090915523012925300325579355120082533667771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2218343203188624228201 : Int) * (3938561266042005871522868 : Int) * (1395945090915523012925300325579355120082533667771 : Int) = (970786734985140724067596919380901704558000052 : Int) * 356236016110300750315369 * 35267365594919774281221531 := rfl
  have hBridge23 : ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH4) = N3.frac (970786734985140724067596919380901704558000052) (1395945090915523012925300325579355120082533667771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1395945090915523012925300325579355120082533667771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9771615636408661090477102279055485840577735674397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1395945090915523012925300325579355120082533667771 + (970786734985140724067596919380901704558000052 : Int) * 7) * (9771615636408661090477102279055485840577735674397 : Int) = (1402740598060418997993773504015021432014439668135 : Int) * 7 * 1395945090915523012925300325579355120082533667771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH4)) = N3.frac (1402740598060418997993773504015021432014439668135) (9771615636408661090477102279055485840577735674397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9771615636408661090477102279055485840577735674397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9771615636408661090477102279055485840577735674397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1402740598060418997993773504015021432014439668135 : Int) * 9771615636408661090477102279055485840577735674397 = (1402740598060418997993773504015021432014439668135 : Int) * 9771615636408661090477102279055485840577735674397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH4)) = q11EdgeS001G000082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 3 2 q11EdgeS001G000082P05LogH4 q11EdgeS001G000082P05LogH3 q11EdgeS001G000082P05LogH4_exact hBridge32
theorem q11EdgeS001G000082P05LogH2_exact : hsum (q11EdgeS001G000082P05LogY ^ 2) 2 4 = q11EdgeS001G000082P05LogH2 := by
  have hBridge1 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt2 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge6 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge8 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogH2 = N3.frac (3496560225633062892906080300429334143932061321561739926654377034389283168) (17405007126376712556275228657646258987205131717109073372984524098244537465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P05LogH3 = N3.frac (1402740598060418997993773504015021432014439668135) (9771615636408661090477102279055485840577735674397) := rfl
  have hInt19 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9771615636408661090477102279055485840577735674397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3481001425275342511255045731529251797441026343421814674596904819648907493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2218343203188624228201 : Int) * (1402740598060418997993773504015021432014439668135 : Int) * (3481001425275342511255045731529251797441026343421814674596904819648907493 : Int) = (3111760071544076330206913780016469298206995627985050411494442948075135 : Int) * 356236016110300750315369 * 9771615636408661090477102279055485840577735674397 := rfl
  have hBridge23 : ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH3) = N3.frac (3111760071544076330206913780016469298206995627985050411494442948075135) (3481001425275342511255045731529251797441026343421814674596904819648907493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3481001425275342511255045731529251797441026343421814674596904819648907493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17405007126376712556275228657646258987205131717109073372984524098244537465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3481001425275342511255045731529251797441026343421814674596904819648907493 + (3111760071544076330206913780016469298206995627985050411494442948075135 : Int) * 5) * (17405007126376712556275228657646258987205131717109073372984524098244537465 : Int) = (3496560225633062892906080300429334143932061321561739926654377034389283168 : Int) * 5 * 3481001425275342511255045731529251797441026343421814674596904819648907493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH3)) = N3.frac (3496560225633062892906080300429334143932061321561739926654377034389283168) (17405007126376712556275228657646258987205131717109073372984524098244537465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17405007126376712556275228657646258987205131717109073372984524098244537465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17405007126376712556275228657646258987205131717109073372984524098244537465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3496560225633062892906080300429334143932061321561739926654377034389283168 : Int) * 17405007126376712556275228657646258987205131717109073372984524098244537465 = (3496560225633062892906080300429334143932061321561739926654377034389283168 : Int) * 17405007126376712556275228657646258987205131717109073372984524098244537465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH3)) = q11EdgeS001G000082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 2 3 q11EdgeS001G000082P05LogH3 q11EdgeS001G000082P05LogH2 q11EdgeS001G000082P05LogH3_exact hBridge32
theorem q11EdgeS001G000082P05LogH1_exact : hsum (q11EdgeS001G000082P05LogY ^ 2) 1 5 = q11EdgeS001G000082P05LogH1 := by
  have hBridge1 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt2 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge6 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge8 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogH1 = N3.frac (6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889) (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P05LogH2 = N3.frac (3496560225633062892906080300429334143932061321561739926654377034389283168) (17405007126376712556275228657646258987205131717109073372984524098244537465) := rfl
  have hInt19 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17405007126376712556275228657646258987205131717109073372984524098244537465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6200290399071833941508359126418803628425989285174384818625502703752820727288541986131880285799585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2218343203188624228201 : Int) * (3496560225633062892906080300429334143932061321561739926654377034389283168 : Int) * (6200290399071833941508359126418803628425989285174384818625502703752820727288541986131880285799585 : Int) = (7756570611072787414468071056631713094656125288305205225306043098072631787965244876949640220768 : Int) * 356236016110300750315369 * 17405007126376712556275228657646258987205131717109073372984524098244537465 := rfl
  have hBridge23 : ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH2) = N3.frac (7756570611072787414468071056631713094656125288305205225306043098072631787965244876949640220768) (6200290399071833941508359126418803628425989285174384818625502703752820727288541986131880285799585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6200290399071833941508359126418803628425989285174384818625502703752820727288541986131880285799585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6200290399071833941508359126418803628425989285174384818625502703752820727288541986131880285799585 + (7756570611072787414468071056631713094656125288305205225306043098072631787965244876949640220768 : Int) * 3) * (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 : Int) = (6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889 : Int) * 3 * 6200290399071833941508359126418803628425989285174384818625502703752820727288541986131880285799585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH2)) = N3.frac (6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889) (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889 : Int) * 18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 = (6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889 : Int) * 18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH2)) = q11EdgeS001G000082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 1 4 q11EdgeS001G000082P05LogH2 q11EdgeS001G000082P05LogH1 q11EdgeS001G000082P05LogH2_exact hBridge32
theorem q11EdgeS001G000082P05LogH0_exact : hsum (q11EdgeS001G000082P05LogY ^ 2) 0 6 = q11EdgeS001G000082P05LogH0 := by
  have hBridge1 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt2 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge6 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge8 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P05LogH0 = N3.frac (2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428) (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P05LogH1 = N3.frac (6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889) (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755) := rfl
  have hInt19 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2218343203188624228201 : Int) * (6223560110905052303751763339588698767709957661039300434301420833047038622652437720762729206461889 : Int) * (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) = (4601997423887354392989737019342628034528861675541826859447810056727188506356905728187088817144801497101900664848510563 : Int) * 356236016110300750315369 * 18600871197215501824525077379256410885277967855523154455876508111258462181865625958395640857398755 := rfl
  have hBridge23 : ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH1) = N3.frac (4601997423887354392989737019342628034528861675541826859447810056727188506356905728187088817144801497101900664848510563) (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 + (4601997423887354392989737019342628034528861675541826859447810056727188506356905728187088817144801497101900664848510563 : Int) * 1) * (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) = (2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428 : Int) * 1 * 2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH1)) = N3.frac (2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428) (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428 : Int) * 2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 = (2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428 : Int) * 2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P05LogY ^ 2) * q11EdgeS001G000082P05LogH1)) = q11EdgeS001G000082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 0 5 q11EdgeS001G000082P05LogH1 q11EdgeS001G000082P05LogH0 q11EdgeS001G000082P05LogH1_exact hBridge32
theorem q11EdgeS001G000082P05LogP0_exact : (q11EdgeS001G000082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P05LogP0 := by
  have hBridge1 : q11EdgeS001G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P05LogP1_exact : (q11EdgeS001G000082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P05LogP1 := by
  have hBridge1 : q11EdgeS001G000082P05LogP1 = N3.frac (2218343203188624228201) (356236016110300750315369) := rfl
  have hBridge2 : q11EdgeS001G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt4 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge8 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge10 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2218343203188624228201 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 1 * 356236016110300750315369 := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogP0 * (q11EdgeS001G000082P05LogY ^ 2)) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2218343203188624228201 : Int) * 356236016110300750315369 = (2218343203188624228201 : Int) * 356236016110300750315369 := rfl
  have hBridge19 : (q11EdgeS001G000082P05LogP0 * (q11EdgeS001G000082P05LogY ^ 2)) = q11EdgeS001G000082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 0 q11EdgeS001G000082P05LogP0 q11EdgeS001G000082P05LogP1 q11EdgeS001G000082P05LogP0_exact hBridge19
theorem q11EdgeS001G000082P05LogP2_exact : (q11EdgeS001G000082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P05LogP2 := by
  have hBridge1 : q11EdgeS001G000082P05LogP2 = N3.frac (4921046567133165758137197635070422923696401) (126904099174138455720481847779941374552957606161) := rfl
  have hBridge2 : q11EdgeS001G000082P05LogP1 = N3.frac (2218343203188624228201) (356236016110300750315369) := rfl
  have hBridge3 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt4 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge8 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge10 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge9.trans hBridge8
  have hInt11 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126904099174138455720481847779941374552957606161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2218343203188624228201 : Int) * (2218343203188624228201 : Int) * (126904099174138455720481847779941374552957606161 : Int) = (4921046567133165758137197635070422923696401 : Int) * 356236016110300750315369 * 356236016110300750315369 := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogP1 * (q11EdgeS001G000082P05LogY ^ 2)) = N3.frac (4921046567133165758137197635070422923696401) (126904099174138455720481847779941374552957606161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126904099174138455720481847779941374552957606161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126904099174138455720481847779941374552957606161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4921046567133165758137197635070422923696401 : Int) * 126904099174138455720481847779941374552957606161 = (4921046567133165758137197635070422923696401 : Int) * 126904099174138455720481847779941374552957606161 := rfl
  have hBridge19 : (q11EdgeS001G000082P05LogP1 * (q11EdgeS001G000082P05LogY ^ 2)) = q11EdgeS001G000082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 1 q11EdgeS001G000082P05LogP1 q11EdgeS001G000082P05LogP2 q11EdgeS001G000082P05LogP1_exact hBridge19
theorem q11EdgeS001G000082P05LogP3_exact : (q11EdgeS001G000082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P05LogP3 := by
  have hBridge1 : q11EdgeS001G000082P05LogP3 = N3.frac (10916570204774570066102668239544577058501459768177294552666404601) (45207810717861591055260334175704568797935407057426164605154608047388409) := rfl
  have hBridge2 : q11EdgeS001G000082P05LogP2 = N3.frac (4921046567133165758137197635070422923696401) (126904099174138455720481847779941374552957606161) := rfl
  have hBridge3 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt4 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge8 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge10 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge9.trans hBridge8
  have hInt11 : (126904099174138455720481847779941374552957606161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45207810717861591055260334175704568797935407057426164605154608047388409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4921046567133165758137197635070422923696401 : Int) * (2218343203188624228201 : Int) * (45207810717861591055260334175704568797935407057426164605154608047388409 : Int) = (10916570204774570066102668239544577058501459768177294552666404601 : Int) * 126904099174138455720481847779941374552957606161 * 356236016110300750315369 := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogP2 * (q11EdgeS001G000082P05LogY ^ 2)) = N3.frac (10916570204774570066102668239544577058501459768177294552666404601) (45207810717861591055260334175704568797935407057426164605154608047388409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45207810717861591055260334175704568797935407057426164605154608047388409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45207810717861591055260334175704568797935407057426164605154608047388409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10916570204774570066102668239544577058501459768177294552666404601 : Int) * 45207810717861591055260334175704568797935407057426164605154608047388409 = (10916570204774570066102668239544577058501459768177294552666404601 : Int) * 45207810717861591055260334175704568797935407057426164605154608047388409 := rfl
  have hBridge19 : (q11EdgeS001G000082P05LogP2 * (q11EdgeS001G000082P05LogY ^ 2)) = q11EdgeS001G000082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 2 q11EdgeS001G000082P05LogP2 q11EdgeS001G000082P05LogP3 q11EdgeS001G000082P05LogP2_exact hBridge19
theorem q11EdgeS001G000082P05LogP4_exact : (q11EdgeS001G000082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P05LogP4 := by
  have hBridge1 : q11EdgeS001G000082P05LogP4 = N3.frac (24216699315893115282863750593267901681947297877708865744240738738605219117485220352801) (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921) := rfl
  have hBridge2 : q11EdgeS001G000082P05LogP3 = N3.frac (10916570204774570066102668239544577058501459768177294552666404601) (45207810717861591055260334175704568797935407057426164605154608047388409) := rfl
  have hBridge3 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt4 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge8 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge10 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge9.trans hBridge8
  have hInt11 : (45207810717861591055260334175704568797935407057426164605154608047388409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10916570204774570066102668239544577058501459768177294552666404601 : Int) * (2218343203188624228201 : Int) * (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 : Int) = (24216699315893115282863750593267901681947297877708865744240738738605219117485220352801 : Int) * 45207810717861591055260334175704568797935407057426164605154608047388409 * 356236016110300750315369 := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogP3 * (q11EdgeS001G000082P05LogY ^ 2)) = N3.frac (24216699315893115282863750593267901681947297877708865744240738738605219117485220352801) (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24216699315893115282863750593267901681947297877708865744240738738605219117485220352801 : Int) * 16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 = (24216699315893115282863750593267901681947297877708865744240738738605219117485220352801 : Int) * 16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 := rfl
  have hBridge19 : (q11EdgeS001G000082P05LogP3 * (q11EdgeS001G000082P05LogY ^ 2)) = q11EdgeS001G000082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 3 q11EdgeS001G000082P05LogP3 q11EdgeS001G000082P05LogP4 q11EdgeS001G000082P05LogP3_exact hBridge19
theorem q11EdgeS001G000082P05LogP5_exact : (q11EdgeS001G000082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P05LogP5 := by
  have hBridge1 : q11EdgeS001G000082P05LogP5 = N3.frac (53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001) (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849) := rfl
  have hBridge2 : q11EdgeS001G000082P05LogP4 = N3.frac (24216699315893115282863750593267901681947297877708865744240738738605219117485220352801) (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921) := rfl
  have hBridge3 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt4 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge8 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge10 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge9.trans hBridge8
  have hInt11 : (16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24216699315893115282863750593267901681947297877708865744240738738605219117485220352801 : Int) * (2218343203188624228201 : Int) * (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 : Int) = (53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001 : Int) * 16104650387199568679242491237451437995911660480972428100325981048708625265684524639303585157921 * 356236016110300750315369 := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogP4 * (q11EdgeS001G000082P05LogY ^ 2)) = N3.frac (53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001) (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001 : Int) * 5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 = (53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001 : Int) * 5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 := rfl
  have hBridge19 : (q11EdgeS001G000082P05LogP4 * (q11EdgeS001G000082P05LogY ^ 2)) = q11EdgeS001G000082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 4 q11EdgeS001G000082P05LogP4 q11EdgeS001G000082P05LogP5 q11EdgeS001G000082P05LogP4_exact hBridge19
theorem q11EdgeS001G000082P05LogP6_exact : (q11EdgeS001G000082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P05LogP6 := by
  have hBridge1 : q11EdgeS001G000082P05LogP6 = N3.frac (119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201) (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281) := rfl
  have hBridge2 : q11EdgeS001G000082P05LogP5 = N3.frac (53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001) (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849) := rfl
  have hBridge3 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hInt4 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge8 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge10 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge9.trans hBridge8
  have hInt11 : (5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53720950331074098380272247066902760010915369872415846373516259259666218334910488761859500394674505553541001 : Int) * (2218343203188624228201 : Int) * (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 : Int) = (119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201 : Int) * 5737056494785186764486537289302307255297941136277637226435859793094287241214448785983488963696835654316087088418387849 * 356236016110300750315369 := rfl
  have hBridge15 : (q11EdgeS001G000082P05LogP5 * (q11EdgeS001G000082P05LogY ^ 2)) = N3.frac (119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201) (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201 : Int) * 2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 = (119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201 : Int) * 2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 := rfl
  have hBridge19 : (q11EdgeS001G000082P05LogP5 * (q11EdgeS001G000082P05LogY ^ 2)) = q11EdgeS001G000082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05LogY ^ 2) 5 q11EdgeS001G000082P05LogP5 q11EdgeS001G000082P05LogP6 q11EdgeS001G000082P05LogP5_exact hBridge19
def q11EdgeS001G000082P05LogPositive : QI := ⟨((936015221917 : Rat) / 1099511627776), ((936015221919 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P05LogPositive_exact : logPos q11EdgeS001G000082P05LogArgument q11EdgeS001G000082P05LogK = q11EdgeS001G000082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P05LogArgument q11EdgeS001G000082P05LogK q11EdgeS001G000082P05LogDown q11EdgeS001G000082P05LogUp q11EdgeS001G000082P05LogY q11EdgeS001G000082P05LogH0 q11EdgeS001G000082P05LogP6 q11EdgeS001G000082P05LogPositive
    q11EdgeS001G000082P05LogDown_exact q11EdgeS001G000082P05LogUp_exact q11EdgeS001G000082P05LogY_exact q11EdgeS001G000082P05LogH0_exact q11EdgeS001G000082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P05LogDown = N3.frac (321977197843) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082P05LogUp = N3.frac (1287908791373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P05LogY = N3.frac (47099290899) (596855104787) := rfl
  have hBridge7 : q11EdgeS001G000082P05LogH0 = N3.frac (2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428) (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865) := rfl
  have hBridge8 : q11EdgeS001G000082P05LogP6 = N3.frac (119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201) (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (321977197843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321977197842 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (596855104787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596855104786 rfl
  have hInt15 : (0 : Int) * 596855104787 ≤ (47099290899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47099290899 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G000082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47099290899 : Int) * (2213368747916184258720306593400730921324236199142432159037253830398027776373919688331830339840426528408795429705927832428 : Int) * (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 : Int) = (104248098524859762471552397721048739342674483042395506592868249936018719195317362797604293217258278301762543533901201004226897472772 : Int) * 596855104787 * 2208766750492296904327316856381388293289707337466890332177806020341300587867562782603643251023281726911693529041079321865 := rfl
  have hBridge21 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0) = N3.frac (104248098524859762471552397721048739342674483042395506592868249936018719195317362797604293217258278301762543533901201004226897472772) (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (104248098524859762471552397721048739342674483042395506592868249936018719195317362797604293217258278301762543533901201004226897472772 : Int) * (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 : Int) = (208496197049719524943104795442097478685348966084791013185736499872037438390634725595208586434516556603525087067802402008453794945544 : Int) * 1 * 1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) = N3.frac (208496197049719524943104795442097478685348966084791013185736499872037438390634725595208586434516556603525087067802402008453794945544) (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1219820322457786822415552347061191207178699687077762796990087195096325421488537629957521311418322081562632244710547970323690130265627114544676983631082147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47099290899 : Int) * (119171505035771898625653355804721220739408835683280307969894879800193056661341820440573754618627439139628365650814162596233969201 : Int) * (1219820322457786822415552347061191207178699687077762796990087195096325421488537629957521311418322081562632244710547970323690130265627114544676983631082147 : Int) = (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699 : Int) * 596855104787 * 2043746149902001344773081288293341348877599688769842273022132564737030535706861607664531635112457184799626745377118734854444146523005307551281 := rfl
  have hBridge31 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) = N3.frac (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699) (1219820322457786822415552347061191207178699687077762796990087195096325421488537629957521311418322081562632244710547970323690130265627114544676983631082147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (596855104787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47099290899 : Int) * (47099290899 : Int) * (356236016110300750315369 : Int) = (2218343203188624228201 : Int) * 596855104787 * 596855104787 := rfl
  have hBridge36 : (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) = N3.frac (2218343203188624228201) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G000082P05LogY ^ 2) = (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogY) := pow_two q11EdgeS001G000082P05LogY
  have hBridge38 : (q11EdgeS001G000082P05LogY ^ 2) = N3.frac (2218343203188624228201) (356236016110300750315369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 356236016110300750315369 - (2218343203188624228201 : Int) * 1) * (356236016110300750315369 : Int) = (354017672907112126087168 : Int) * 1 * 356236016110300750315369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2)) = N3.frac (354017672907112126087168) (356236016110300750315369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1219820322457786822415552347061191207178699687077762796990087195096325421488537629957521311418322081562632244710547970323690130265627114544676983631082147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356236016110300750315369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1212224290616363637098805507505949100905363866530198740663077122279614240036779957632056445025029102315859433283509177257109565697931639701965855348752384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354017672907112126087168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699 : Int) * 356236016110300750315369 * (1212224290616363637098805507505949100905363866530198740663077122279614240036779957632056445025029102315859433283509177257109565697931639701965855348752384 : Int) = (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699 : Int) * 1219820322457786822415552347061191207178699687077762796990087195096325421488537629957521311418322081562632244710547970323690130265627114544676983631082147 * (354017672907112126087168 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))) = N3.frac (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699) (1212224290616363637098805507505949100905363866530198740663077122279614240036779957632056445025029102315859433283509177257109565697931639701965855348752384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1212224290616363637098805507505949100905363866530198740663077122279614240036779957632056445025029102315859433283509177257109565697931639701965855348752384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699 : Int) * (606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 : Int) = (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699 : Int) * 1 * 1212224290616363637098805507505949100905363866530198740663077122279614240036779957632056445025029102315859433283509177257109565697931639701965855348752384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2)))) = N3.frac (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699) (606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G000082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G000082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G000082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G000082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1287908791373 : Int) * 274877906944 - (321977197843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G000082P05LogUp - q11EdgeS001G000082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287908791372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (321977197843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1287908791372 : Int) = (1 : Int) * 1099511627776 * (321977197843 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G000082P05LogUp - q11EdgeS001G000082P05LogDown) / q11EdgeS001G000082P05LogDown) = N3.frac (1) (1287908791372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((208496197049719524943104795442097478685348966084791013185736499872037438390634725595208586434516556603525087067802402008453794945544 : Int) * 606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 - (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699 : Int) * 1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755) * (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) = (5272238463537148652304252141886104272341261275070560061501111011800620514995902637219894395073602151937695238642594582069178507858500523134819979931705083 : Int) * 1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 * 606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) = N3.frac (5272238463537148652304252141886104272341261275070560061501111011800620514995902637219894395073602151937695238642594582069178507858500523134819979931705083) (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G000082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5272238463537148652304252141886104272341261275070560061501111011800620514995902637219894395073602151937695238642594582069178507858500523134819979931705083 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560) * (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 : Int) = (2706442767889975048861241148762296041901164834166131081987309427409928049198433723032394856548664639846797124515782810388744902056243706339322431808676657072862796578827 : Int) * 33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) + ((q11EdgeS001G000082P05LogK : Rat) * L2.lo)) = N3.frac (2706442767889975048861241148762296041901164834166131081987309427409928049198433723032394856548664639846797124515782810388744902056243706339322431808676657072862796578827) (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((208496197049719524943104795442097478685348966084791013185736499872037438390634725595208586434516556603525087067802402008453794945544 : Int) * 606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 + (5612893382551464054379185708982115013203808625137710655632387078159931772052528128604807611247378560140774672539635700309108797263305601699 : Int) * 1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755) * (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) = (5272238463537766070576332802932085982769249307722012480449876159972740077574500229714820173167748680774932450284210067283157867785534525102518943547891973 : Int) * 1318313710315121352668596416062064939427963361852363600355021650186566415875558885489198793277466160092501159171443226279313475267755 * 606112145308181818549402753752974550452681933265099370331538561139807120018389978816028222512514551157929716641754588628554782848965819850982927674376192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) = N3.frac (5272238463537766070576332802932085982769249307722012480449876159972740077574500229714820173167748680774932450284210067283157867785534525102518943547891973) (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287908791372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5272238463537766070576332802932085982769249307722012480449876159972740077574500229714820173167748680774932450284210067283157867785534525102518943547891973 : Int) * 1287908791372 + (1 : Int) * 33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560) * (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) = (5272238463563650021532547038653150686463920750104052816847782974344514395183292252822099993139855276333192481421782605859082160878061972588722886717448453 : Int) * 33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 * 1287908791372 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) + ((q11EdgeS001G000082P05LogUp - q11EdgeS001G000082P05LogDown) / q11EdgeS001G000082P05LogDown)) = N3.frac (5272238463563650021532547038653150686463920750104052816847782974344514395183292252822099993139855276333192481421782605859082160878061972588722886717448453) (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G000082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5272238463563650021532547038653150686463920750104052816847782974344514395183292252822099993139855276333192481421782605859082160878061972588722886717448453 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560) * (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 : Int) = (2706442767892502416382682709961388564917415122794700337398607174914493702575549376686960189883326559748681088579177006336734345590604396630581569900950034500135980498933 : Int) * 33336167991950000020217151456413600274897506329580465368234620862689391601011448834881552238188300313686134415296502374570513056693120091804061022090690560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) + ((q11EdgeS001G000082P05LogUp - q11EdgeS001G000082P05LogDown) / q11EdgeS001G000082P05LogDown)) + ((q11EdgeS001G000082P05LogK : Rat) * L2.hi)) = N3.frac (2706442767892502416382682709961388564917415122794700337398607174914493702575549376686960189883326559748681088579177006336734345590604396630581569900950034500135980498933) (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936015221917 : Int) * 3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 ≤ (2706442767889975048861241148762296041901164834166131081987309427409928049198433723032394856548664639846797124515782810388744902056243706339322431808676657072862796578827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3130336205964795068886703901854817058563671189868970637495976378827887680570723179679926379682371336750847663768039966290220510294598088687918636685516902697638666698752 rfl
  have hInt114 : (2706442767889975048861241148762296041901164834166131081987309427409928049198433723032394856548664639846797124515782810388744902056243706339322431808676657072862796578827 : Int) * 1099511627776 < ((936015221917 : Int)+1) * 3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48848516167887733334322657632869124879160453195572644844514044631107337531107191688629856411941361011273004194654428257290881983417056785948877170483097302361333301247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) + ((q11EdgeS001G000082P05LogK : Rat) * L2.lo))) = N3.frac (936015221917) 1099511627776 := root129_rdn_cert (936015221917 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936015221919 : Int)-1) * 3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 < (2706442767892502416382682709961388564917415122794700337398607174914493702575549376686960189883326559748681088579177006336734345590604396630581569900950034500135980498933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2730021461320517802738619737995231024948844222028710094502709491902316600010265676845531857549826175402766638129922066672070287665917411684319626279870411727615461163007 rfl
  have hInt118 : (2706442767892502416382682709961388564917415122794700337398607174914493702575549376686960189883326559748681088579177006336734345590604396630581569900950034500135980498933 : Int) * 1099511627776 ≤ (936015221919 : Int) * 3179184722132682802221026559487686183442831643064543282340490423458995018101830371368556236094312697762120667962694394547511392278015145473867513856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 449163260812164999482406821492455158493987421035833187837780931556678418091564694523024378544486522359354029832772327875441104612097733789547887576129588272384538836992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) + ((q11EdgeS001G000082P05LogUp - q11EdgeS001G000082P05LogDown) / q11EdgeS001G000082P05LogDown)) + ((q11EdgeS001G000082P05LogK : Rat) * L2.hi))) = N3.frac (936015221919) 1099511627776 := root129_rup_cert (936015221919 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G000082P05LogPositive.lo = N3.frac (936015221917) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G000082P05LogPositive.hi = N3.frac (936015221919) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936015221917 : Int) * 1099511627776 = (936015221917 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) + ((q11EdgeS001G000082P05LogK : Rat) * L2.lo))) = q11EdgeS001G000082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936015221919 : Int) * 1099511627776 = (936015221919 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P05LogY * q11EdgeS001G000082P05LogP6) / ((1 : Rat) - (q11EdgeS001G000082P05LogY ^ 2))))) + ((q11EdgeS001G000082P05LogUp - q11EdgeS001G000082P05LogDown) / q11EdgeS001G000082P05LogDown)) + ((q11EdgeS001G000082P05LogK : Rat) * L2.hi))) = q11EdgeS001G000082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G000082P05LogValue : QI := ⟨((936015221917 : Rat) / 1099511627776), ((936015221919 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P05LogValue_exact : logI q11EdgeS001G000082P05LogArgument = q11EdgeS001G000082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P05LogArgument q11EdgeS001G000082P05LogK q11EdgeS001G000082P05LogPositive q11EdgeS001G000082P05LogValue q11EdgeS001G000082P05LogK_exact q11EdgeS001G000082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P05LogArgument = N3.frac (916882244144778757868242117060996325282089) (391379690662672908794031374121453006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391379690662672908794031374121453006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391379690662672908794031374121453006249999 rfl
  have hInt7 : (0 : Int) * 391379690662672908794031374121453006250000 < (916882244144778757868242117060996325282089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916882244144778757868242117060996325282088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P05LogPositive.lo = N3.frac (936015221917) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G000082P05LogPositive.hi = N3.frac (936015221919) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082P05LogValue.lo = N3.frac (936015221917) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G000082P05LogValue.hi = N3.frac (936015221919) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936015221917 : Int) * 1099511627776 = (936015221917 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G000082P05LogPositive.lo = q11EdgeS001G000082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936015221919 : Int) * 1099511627776 = (936015221919 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082P05LogPositive.hi = q11EdgeS001G000082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P05AtanMagnitude : Rat := ((956506331580010803533 : Rat) / 44473382962500000000)
def q11EdgeS001G000082P05AtanReduced : Rat := ((44473382962500000000 : Rat) / 956506331580010803533)
def q11EdgeS001G000082P05AtanRatio : Rat := ((44473382962500000000 : Rat) / 956506331580010803533)
def q11EdgeS001G000082P05AtanDown : Rat := ((6390313383 : Rat) / 137438953472)
def q11EdgeS001G000082P05AtanUp : Rat := ((51122507065 : Rat) / 1099511627776)
def q11EdgeS001G000082P05AtanIndex : Nat := 0
theorem q11EdgeS001G000082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P05AtanArgument = q11EdgeS001G000082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P05AtanArgument = N3.frac (956506331580010803533) (44473382962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt5 : (0 : Int) * 44473382962500000000 ≤ (956506331580010803533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956506331580010803533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P05AtanMagnitude = N3.frac (956506331580010803533) (44473382962500000000) := rfl
  have hInt8 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956506331580010803533 : Int) * 44473382962500000000 = (956506331580010803533 : Int) * 44473382962500000000 := rfl
  have hBridge11 : q11EdgeS001G000082P05AtanArgument = q11EdgeS001G000082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P05AtanMagnitude = q11EdgeS001G000082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P05AtanMagnitude = N3.frac (956506331580010803533) (44473382962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt5 : (1 : Int) * 44473382962500000000 < (956506331580010803533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912032948617510803532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 44473382962500000000 * (956506331580010803533 : Int) = (44473382962500000000 : Int) * 1 * (956506331580010803533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P05AtanMagnitude) = N3.frac (44473382962500000000) (956506331580010803533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P05AtanReduced = N3.frac (44473382962500000000) (956506331580010803533) := rfl
  have hInt14 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (44473382962500000000 : Int) * 956506331580010803533 = (44473382962500000000 : Int) * 956506331580010803533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P05AtanMagnitude) = q11EdgeS001G000082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P05AtanIndex_exact : atIdx q11EdgeS001G000082P05AtanReduced = q11EdgeS001G000082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P05AtanReduced = N3.frac (44473382962500000000) (956506331580010803533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (956506331580010803533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956506331580010803532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (44473382962500000000 : Int) * 8 < (1 : Int) * 956506331580010803533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600719267880010803532 rfl
  have hBridge13 : q11EdgeS001G000082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P05AtanIndex]
theorem q11EdgeS001G000082P05AtanRatio_exact : (q11EdgeS001G000082P05AtanReduced - (q11EdgeS001G000082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P05AtanReduced * ((q11EdgeS001G000082P05AtanIndex : Rat) / 4)) = q11EdgeS001G000082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P05AtanReduced = N3.frac (44473382962500000000) (956506331580010803533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((44473382962500000000 : Int) * 1 - (0 : Int) * 956506331580010803533) * (956506331580010803533 : Int) = (44473382962500000000 : Int) * 956506331580010803533 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P05AtanReduced - ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (44473382962500000000) (956506331580010803533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44473382962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956506331580010803533 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P05AtanReduced * ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P05AtanReduced * ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (44473382962500000000 : Int) * 1 * (956506331580010803533 : Int) = (44473382962500000000 : Int) * 956506331580010803533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P05AtanReduced - ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P05AtanReduced * ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (44473382962500000000) (956506331580010803533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P05AtanRatio = N3.frac (44473382962500000000) (956506331580010803533) := rfl
  have hInt35 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (956506331580010803533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (44473382962500000000 : Int) * 956506331580010803533 = (44473382962500000000 : Int) * 956506331580010803533 := rfl
  have hBridge38 : ((q11EdgeS001G000082P05AtanReduced - ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P05AtanReduced * ((q11EdgeS001G000082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P05AtanDown_exact : rdn q11EdgeS001G000082P05AtanRatio = q11EdgeS001G000082P05AtanDown := by
  have hBridge1 : q11EdgeS001G000082P05AtanRatio = N3.frac (44473382962500000000) (956506331580010803533) := rfl
  have hInt2 : 0 < (956506331580010803533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51122507064 : Int) * 956506331580010803533 ≤ (44473382962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 843971581587891342888 rfl
  have hInt4 : (44473382962500000000 : Int) * 1099511627776 < ((51122507064 : Int)+1) * 956506331580010803533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112534749992119460644 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P05AtanRatio) = N3.frac (51122507064) 1099511627776 := root129_rdn_cert (51122507064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51122507064 : Int) * 137438953472 = (6390313383 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P05AtanRatio) = q11EdgeS001G000082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P05AtanUp_exact : rup q11EdgeS001G000082P05AtanRatio = q11EdgeS001G000082P05AtanUp := by
  have hBridge1 : q11EdgeS001G000082P05AtanRatio = N3.frac (44473382962500000000) (956506331580010803533) := rfl
  have hInt2 : 0 < (956506331580010803533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51122507065 : Int)-1) * 956506331580010803533 < (44473382962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843971581587891342887 rfl
  have hInt4 : (44473382962500000000 : Int) * 1099511627776 ≤ (51122507065 : Int) * 956506331580010803533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112534749992119460645 rfl
  have hBridge5 : (rup q11EdgeS001G000082P05AtanRatio) = N3.frac (51122507065) 1099511627776 := root129_rup_cert (51122507065 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P05AtanUp = N3.frac (51122507065) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51122507065 : Int) * 1099511627776 = (51122507065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P05AtanRatio) = q11EdgeS001G000082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P05AtanH0 : Rat := ((925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G000082P05AtanH1 : Rat := ((48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G000082P05AtanH2 : Rat := ((518178923945838260812712072606848777229296376540908255422440105204333 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G000082P05AtanH3 : Rat := ((3918343310199922241336271910780799916611690535 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G000082P05AtanH4 : Rat := ((207416600300067849260423 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G000082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P05AtanP1 : Rat := ((40836105132948904689 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G000082P05AtanP2 : Rat := ((1667587482429255880705403948004806186721 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G000082P05AtanP3 : Rat := ((68097777750870677478409951957234309516123651137287766434769 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G000082P05AtanP4 : Rat := ((2780848011554743790662694518012559331034337830725501649135660248446797116731841 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G000082P05AtanP5 : Rat := ((113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G000082P05AtanP6 : Rat := ((4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G000082P05AtanH6_exact : hsum (-q11EdgeS001G000082P05AtanDown ^ 2) 6 0 = q11EdgeS001G000082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge8 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (-40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P05AtanH5_exact : hsum (-q11EdgeS001G000082P05AtanDown ^ 2) 5 1 = q11EdgeS001G000082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge8 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (-40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40836105132948904689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH6)) = q11EdgeS001G000082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P05AtanDown ^ 2) 5 0 q11EdgeS001G000082P05AtanH6 q11EdgeS001G000082P05AtanH5 q11EdgeS001G000082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92c7174385df51b0 : q11EdgeS001G000082P05AtanH4 = N3.frac (207416600300067849260423) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanH4_exact : hsum (-q11EdgeS001G000082P05AtanDown ^ 2) 4 2 = q11EdgeS001G000082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge8 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (-40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P05AtanH4 = N3.frac (207416600300067849260423) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_92c7174385df51b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40836105132948904689 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-40836105132948904689 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH5) = N3.frac (-40836105132948904689) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-40836105132948904689 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207416600300067849260423 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH5)) = N3.frac (207416600300067849260423) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207416600300067849260423 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207416600300067849260423 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH5)) = q11EdgeS001G000082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P05AtanDown ^ 2) 4 1 q11EdgeS001G000082P05AtanH5 q11EdgeS001G000082P05AtanH4 q11EdgeS001G000082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5364a2fe90bb0dad : q11EdgeS001G000082P05AtanH3 = N3.frac (3918343310199922241336271910780799916611690535) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanH3_exact : hsum (-q11EdgeS001G000082P05AtanDown ^ 2) 3 3 = q11EdgeS001G000082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge8 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (-40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P05AtanH3 = N3.frac (3918343310199922241336271910780799916611690535) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5364a2fe90bb0dad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P05AtanH4 = N3.frac (207416600300067849260423) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_92c7174385df51b0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40836105132948904689 : Int) * (207416600300067849260423 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-941120677352490224859215029330244062980383 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH4) = N3.frac (-941120677352490224859215029330244062980383) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-941120677352490224859215029330244062980383 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3918343310199922241336271910780799916611690535 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH4)) = N3.frac (3918343310199922241336271910780799916611690535) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3918343310199922241336271910780799916611690535 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3918343310199922241336271910780799916611690535 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH4)) = q11EdgeS001G000082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P05AtanDown ^ 2) 3 2 q11EdgeS001G000082P05AtanH4 q11EdgeS001G000082P05AtanH3 q11EdgeS001G000082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57b3b0931dbd2f33 : q11EdgeS001G000082P05AtanH2 = N3.frac (518178923945838260812712072606848777229296376540908255422440105204333) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanH2_exact : hsum (-q11EdgeS001G000082P05AtanDown ^ 2) 2 4 = q11EdgeS001G000082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge8 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (-40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P05AtanH2 = N3.frac (518178923945838260812712072606848777229296376540908255422440105204333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_57b3b0931dbd2f33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P05AtanH3 = N3.frac (3918343310199922241336271910780799916611690535) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5364a2fe90bb0dad
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-40836105132948904689 : Int) * (3918343310199922241336271910780799916611690535 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-160009879362311046925593563655822647643730718599552967760878418615 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH3) = N3.frac (-160009879362311046925593563655822647643730718599552967760878418615) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-160009879362311046925593563655822647643730718599552967760878418615 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518178923945838260812712072606848777229296376540908255422440105204333 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH3)) = N3.frac (518178923945838260812712072606848777229296376540908255422440105204333) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518178923945838260812712072606848777229296376540908255422440105204333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518178923945838260812712072606848777229296376540908255422440105204333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH3)) = q11EdgeS001G000082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P05AtanDown ^ 2) 2 3 q11EdgeS001G000082P05AtanH3 q11EdgeS001G000082P05AtanH2 q11EdgeS001G000082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de92b08c30b403d9 : q11EdgeS001G000082P05AtanH1 = N3.frac (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanH1_exact : hsum (-q11EdgeS001G000082P05AtanDown ^ 2) 1 5 = q11EdgeS001G000082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge8 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (-40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P05AtanH1 = N3.frac (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_de92b08c30b403d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P05AtanH2 = N3.frac (518178923945838260812712072606848777229296376540908255422440105204333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_57b3b0931dbd2f33
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-40836105132948904689 : Int) * (518178923945838260812712072606848777229296376540908255422440105204333 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-21160409015930585903089126266739681406664741761037983777067850651986445821587000886817437 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH2) = N3.frac (-21160409015930585903089126266739681406664741761037983777067850651986445821587000886817437) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-21160409015930585903089126266739681406664741761037983777067850651986445821587000886817437 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH2)) = N3.frac (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH2)) = q11EdgeS001G000082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P05AtanDown ^ 2) 1 4 q11EdgeS001G000082P05AtanH2 q11EdgeS001G000082P05AtanH1 q11EdgeS001G000082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f993ab1c2773e2d : q11EdgeS001G000082P05AtanH0 = N3.frac (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanH0_exact : hsum (-q11EdgeS001G000082P05AtanDown ^ 2) 0 6 = q11EdgeS001G000082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge8 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (-40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P05AtanH0 = N3.frac (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6f993ab1c2773e2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P05AtanH1 = N3.frac (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_de92b08c30b403d9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-40836105132948904689 : Int) * (48952696953500779693125206998550442956080963997303477079600926010633840688090528489877547049 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-666345826444848466223601518482676850048237078673948000777472399977211404412012185679029599346591082966204737587 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH1) = N3.frac (-666345826444848466223601518482676850048237078673948000777472399977211404412012185679029599346591082966204737587) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-666345826444848466223601518482676850048237078673948000777472399977211404412012185679029599346591082966204737587 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH1)) = N3.frac (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P05AtanDown ^ 2)) * q11EdgeS001G000082P05AtanH1)) = q11EdgeS001G000082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P05AtanDown ^ 2) 0 5 q11EdgeS001G000082P05AtanH1 q11EdgeS001G000082P05AtanH0 q11EdgeS001G000082P05AtanH1_exact hBridge33
theorem q11EdgeS001G000082P05AtanP0_exact : (q11EdgeS001G000082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98c865a6605d4037 : q11EdgeS001G000082P05AtanP1 = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanP1_exact : (q11EdgeS001G000082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P05AtanP1 = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_98c865a6605d4037
  have hBridge2 : q11EdgeS001G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge10 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40836105132948904689 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05AtanP0 * (q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40836105132948904689 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (40836105132948904689 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P05AtanP0 * (q11EdgeS001G000082P05AtanDown ^ 2)) = q11EdgeS001G000082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05AtanDown ^ 2) 0 q11EdgeS001G000082P05AtanP0 q11EdgeS001G000082P05AtanP1 q11EdgeS001G000082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6632604f3ba3c0a4 : q11EdgeS001G000082P05AtanP2 = N3.frac (1667587482429255880705403948004806186721) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanP2_exact : (q11EdgeS001G000082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P05AtanP2 = N3.frac (1667587482429255880705403948004806186721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6632604f3ba3c0a4
  have hBridge2 : q11EdgeS001G000082P05AtanP1 = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_98c865a6605d4037
  have hBridge3 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge10 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40836105132948904689 : Int) * (40836105132948904689 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1667587482429255880705403948004806186721 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05AtanP1 * (q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (1667587482429255880705403948004806186721) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1667587482429255880705403948004806186721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1667587482429255880705403948004806186721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P05AtanP1 * (q11EdgeS001G000082P05AtanDown ^ 2)) = q11EdgeS001G000082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05AtanDown ^ 2) 1 q11EdgeS001G000082P05AtanP1 q11EdgeS001G000082P05AtanP2 q11EdgeS001G000082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_baa080b13020b3b8 : q11EdgeS001G000082P05AtanP3 = N3.frac (68097777750870677478409951957234309516123651137287766434769) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanP3_exact : (q11EdgeS001G000082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P05AtanP3 = N3.frac (68097777750870677478409951957234309516123651137287766434769) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_baa080b13020b3b8
  have hBridge2 : q11EdgeS001G000082P05AtanP2 = N3.frac (1667587482429255880705403948004806186721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6632604f3ba3c0a4
  have hBridge3 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge10 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1667587482429255880705403948004806186721 : Int) * (40836105132948904689 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (68097777750870677478409951957234309516123651137287766434769 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05AtanP2 * (q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (68097777750870677478409951957234309516123651137287766434769) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68097777750870677478409951957234309516123651137287766434769 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (68097777750870677478409951957234309516123651137287766434769 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P05AtanP2 * (q11EdgeS001G000082P05AtanDown ^ 2)) = q11EdgeS001G000082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05AtanDown ^ 2) 2 q11EdgeS001G000082P05AtanP2 q11EdgeS001G000082P05AtanP3 q11EdgeS001G000082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b5bbfa05d12a7468 : q11EdgeS001G000082P05AtanP4 = N3.frac (2780848011554743790662694518012559331034337830725501649135660248446797116731841) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanP4_exact : (q11EdgeS001G000082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P05AtanP4 = N3.frac (2780848011554743790662694518012559331034337830725501649135660248446797116731841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b5bbfa05d12a7468
  have hBridge2 : q11EdgeS001G000082P05AtanP3 = N3.frac (68097777750870677478409951957234309516123651137287766434769) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_baa080b13020b3b8
  have hBridge3 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge10 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68097777750870677478409951957234309516123651137287766434769 : Int) * (40836105132948904689 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2780848011554743790662694518012559331034337830725501649135660248446797116731841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05AtanP3 * (q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (2780848011554743790662694518012559331034337830725501649135660248446797116731841) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2780848011554743790662694518012559331034337830725501649135660248446797116731841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2780848011554743790662694518012559331034337830725501649135660248446797116731841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P05AtanP3 * (q11EdgeS001G000082P05AtanDown ^ 2)) = q11EdgeS001G000082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05AtanDown ^ 2) 3 q11EdgeS001G000082P05AtanP3 q11EdgeS001G000082P05AtanP4 q11EdgeS001G000082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_623bea04a5ebf118 : q11EdgeS001G000082P05AtanP5 = N3.frac (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanP5_exact : (q11EdgeS001G000082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P05AtanP5 = N3.frac (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_623bea04a5ebf118
  have hBridge2 : q11EdgeS001G000082P05AtanP4 = N3.frac (2780848011554743790662694518012559331034337830725501649135660248446797116731841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b5bbfa05d12a7468
  have hBridge3 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge10 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2780848011554743790662694518012559331034337830725501649135660248446797116731841 : Int) * (40836105132948904689 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05AtanP4 * (q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P05AtanP4 * (q11EdgeS001G000082P05AtanDown ^ 2)) = q11EdgeS001G000082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05AtanDown ^ 2) 4 q11EdgeS001G000082P05AtanP4 q11EdgeS001G000082P05AtanP5 q11EdgeS001G000082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e4f18fbf5a1e041 : q11EdgeS001G000082P05AtanP6 = N3.frac (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanP6_exact : (q11EdgeS001G000082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P05AtanP6 = N3.frac (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1e4f18fbf5a1e041
  have hBridge2 : q11EdgeS001G000082P05AtanP5 = N3.frac (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_623bea04a5ebf118
  have hBridge3 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6390313383 : Int) * (6390313383 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (40836105132948904689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P05AtanDown ^ 2) = (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanDown) := pow_two q11EdgeS001G000082P05AtanDown
  have hBridge10 : (q11EdgeS001G000082P05AtanDown ^ 2) = N3.frac (40836105132948904689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113559001758601427926386615851114405784022522467620591565128715622548707574398006079006536280502449 : Int) * (40836105132948904689 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P05AtanP5 * (q11EdgeS001G000082P05AtanDown ^ 2)) = N3.frac (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P05AtanP5 * (q11EdgeS001G000082P05AtanDown ^ 2)) = q11EdgeS001G000082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P05AtanDown ^ 2) 5 q11EdgeS001G000082P05AtanP5 q11EdgeS001G000082P05AtanP6 q11EdgeS001G000082P05AtanP5_exact hBridge19
def q11EdgeS001G000082P05AtanSeries : QI := ⟨((1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Rat) / (5005 * 2 ^ 481)), ((1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G000082P05AtanShifted : QI := ⟨((1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Rat) / (5005 * 2 ^ 481)), ((1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G000082P05AtanPositive : QI := ⟨((908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821 : Rat) / (95462799072265625 * 2 ^ 481)), ((908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G000082P05AtanValue : QI := ⟨((838011555527 : Rat) / 549755813888), ((104751444441 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_52072486e59267e5 : q11EdgeS001G000082P05AtanSeries.lo = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bec730bb3a49592c : q11EdgeS001G000082P05AtanSeries.hi = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanSeries_exact : atser q11EdgeS001G000082P05AtanRatio = q11EdgeS001G000082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P05AtanRatio q11EdgeS001G000082P05AtanDown q11EdgeS001G000082P05AtanUp q11EdgeS001G000082P05AtanH0 q11EdgeS001G000082P05AtanP6 q11EdgeS001G000082P05AtanSeries
    q11EdgeS001G000082P05AtanDown_exact q11EdgeS001G000082P05AtanUp_exact q11EdgeS001G000082P05AtanH0_exact q11EdgeS001G000082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P05AtanDown = N3.frac (6390313383) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G000082P05AtanUp = N3.frac (51122507065) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P05AtanH0 = N3.frac (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6f993ab1c2773e2d
  have hBridge7 : q11EdgeS001G000082P05AtanP6 = N3.frac (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1e4f18fbf5a1e041
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6390313383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6390313383 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6390313383 : Int) * (925223082006311163296925228959745552822540851002942077826864920216880874656771220565449663523864622400343840200653 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (5912465443205436717278639693371801174476616224228309732310842456595161115835910662348637812229399036405158825835846271239099 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanH0) = N3.frac (5912465443205436717278639693371801174476616224228309732310842456595161115835910662348637812229399036405158825835846271239099) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6390313383 : Int) * (4637307334606977465334140742815249340564016798867494235892761686283634339441625710601722097986390055885685661132083361 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (29633847121423027141904178155617848957488161318039767659300873956687956053212185525735069705609265725984414998463555232469920263 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanP6) = N3.frac (29633847121423027141904178155617848957488161318039767659300873956687956053212185525735069705609265725984414998463555232469920263) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29633847121423027141904178155617848957488161318039767659300873956687956053212185525735069705609265725984414998463555232469920263 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (29633847121423027141904178155617848957488161318039767659300873956687956053212185525735069705609265725984414998463555232469920263 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanP6) / (13 : Rat)) = N3.frac (29633847121423027141904178155617848957488161318039767659300873956687956053212185525735069705609265725984414998463555232469920263) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5912465443205436717278639693371801174476616224228309732310842456595161115835910662348637812229399036405158825835846271239099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (29633847121423027141904178155617848957488161318039767659300873956687956053212185525735069705609265725984414998463555232469920263 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanH0) - ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanP6) / (13 : Rat))) = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5912465443205436717278639693371801174476616224228309732310842456595161115835910662348637812229399036405158825835846271239099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (29633847121423027141904178155617848957488161318039767659300873956687956053212185525735069705609265725984414998463555232469920263 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1451883089286155577328150158551413466298934533368899807050904549832215676556425519006902521390552653679667032486065943103021682904588113986325296263 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanH0) + ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanP6) / (13 : Rat))) = N3.frac (1451883089286155577328150158551413466298934533368899807050904549832215676556425519006902521390552653679667032486065943103021682904588113986325296263) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51122507065 : Int) * 137438953472 - (6390313383 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G000082P05AtanUp - q11EdgeS001G000082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1451883089286155577328150158551413466298934533368899807050904549832215676556425519006902521390552653679667032486065943103021682904588113986325296263 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanH0) + ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P05AtanUp - q11EdgeS001G000082P05AtanDown)) = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P05AtanSeries.lo = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_52072486e59267e5
  have hBridge52 : q11EdgeS001G000082P05AtanSeries.hi = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bec730bb3a49592c
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanH0) - ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanP6) / (13 : Rat))) = q11EdgeS001G000082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanH0) + ((q11EdgeS001G000082P05AtanDown * q11EdgeS001G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P05AtanUp - q11EdgeS001G000082P05AtanDown)) = q11EdgeS001G000082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d16a645a29c0cefb : q11EdgeS001G000082P05AtanShifted.lo = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c6d4fd241204c6a : q11EdgeS001G000082P05AtanShifted.hi = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanShifted_exact : atanS q11EdgeS001G000082P05AtanReduced = q11EdgeS001G000082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P05AtanReduced q11EdgeS001G000082P05AtanRatio q11EdgeS001G000082P05AtanIndex q11EdgeS001G000082P05AtanSeries q11EdgeS001G000082P05AtanShifted
    q11EdgeS001G000082P05AtanIndex_exact q11EdgeS001G000082P05AtanRatio_exact q11EdgeS001G000082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P05AtanSeries.lo = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_52072486e59267e5
  have hBridge5 : q11EdgeS001G000082P05AtanSeries.hi = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bec730bb3a49592c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P05AtanSeries.lo) = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P05AtanSeries.hi) = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P05AtanShifted.lo = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d16a645a29c0cefb
  have hBridge17 : q11EdgeS001G000082P05AtanShifted.hi = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c6d4fd241204c6a
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P05AtanSeries.lo) = q11EdgeS001G000082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P05AtanSeries.hi) = q11EdgeS001G000082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2eb42d1c1f2d79da : q11EdgeS001G000082P05AtanPositive.lo = N3.frac (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b1bc0ae24bf4198 : q11EdgeS001G000082P05AtanPositive.hi = N3.frac (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P05AtanPositive_exact : atanP q11EdgeS001G000082P05AtanMagnitude = q11EdgeS001G000082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P05AtanMagnitude q11EdgeS001G000082P05AtanReduced q11EdgeS001G000082P05AtanShifted q11EdgeS001G000082P05AtanPositive
    q11EdgeS001G000082P05AtanReduced_exact q11EdgeS001G000082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P05AtanMagnitude = N3.frac (956506331580010803533) (44473382962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt7 : (1 : Int) * 44473382962500000000 < (956506331580010803533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912032948617510803532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082P05AtanShifted.lo = N3.frac (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d16a645a29c0cefb
  have hBridge24 : q11EdgeS001G000082P05AtanShifted.hi = N3.frac (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c6d4fd241204c6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1451883089314576107133615099857658510505805335669212111818404759923691133172824734921024057376861920936091928155062946389266700252692338057819174023 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P05AtanShifted.hi) = N3.frac (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1451883089286155554510087875055682567032717353543156109785020334941594578894752572357176360417169798863663359166931334095022134087650584984486693753 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P05AtanShifted.lo) = N3.frac (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P05AtanPositive.lo = N3.frac (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2eb42d1c1f2d79da
  have hBridge46 : q11EdgeS001G000082P05AtanPositive.hi = N3.frac (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b1bc0ae24bf4198
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P05AtanShifted.hi) = q11EdgeS001G000082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P05AtanShifted.lo) = q11EdgeS001G000082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P05AtanValue_exact : atanI q11EdgeS001G000082P05AtanArgument = q11EdgeS001G000082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P05AtanArgument q11EdgeS001G000082P05AtanMagnitude q11EdgeS001G000082P05AtanPositive q11EdgeS001G000082P05AtanValue
    q11EdgeS001G000082P05AtanMagnitude_exact q11EdgeS001G000082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P05AtanArgument = N3.frac (956506331580010803533) (44473382962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt7 : (0 : Int) * 44473382962500000000 ≤ (956506331580010803533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956506331580010803533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P05AtanPositive.lo = N3.frac (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2eb42d1c1f2d79da
  have hBridge10 : q11EdgeS001G000082P05AtanPositive.hi = N3.frac (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b1bc0ae24bf4198
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1676023111054 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 499481695072232369680480204492392036161068424067187676526024804639738856227796749998803872467717037200846120083780983643817243891297310375742868599329765873156096 rfl
  have hInt13 : (908536239287988690990936314796217371148950280980890992948635026606354068363187216626852082716152621164870621321709429506370399260932951960462526394802156272452821 : Int) * 1099511627776 < ((1676023111054 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96540014153671756222263864992883131695977081610538329411554563300209628299521324368800651985742790819437914273772122572297453308517976945652331400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P05AtanPositive.lo) = N3.frac (1676023111054) 1099511627776 := root129_rdn_cert (1676023111054 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1676023111056 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 499482176878345907760908684955053833744675637521482494878090820946240949815691859576401109336787754704774016895261252460886603184162073488689347045711621990121471 rfl
  have hInt17 : (908536239288530770015819026964821103346783092784273942313032109164461031718796594838695526634144667356266378795587515318954206330094713331107089143763574017653547 : Int) * 1099511627776 ≤ (1676023111056 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96539532347558218141835384530221334112369868156243511059488546993707534711626214791203415116672073315510017462291853755228094015653213832705852954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G000082P05AtanPositive.hi) = N3.frac (1676023111056) 1099511627776 := root129_rup_cert (1676023111056 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P05AtanValue.lo = N3.frac (838011555527) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G000082P05AtanValue.hi = N3.frac (104751444441) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676023111054 : Int) * 549755813888 = (838011555527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P05AtanPositive.lo) = q11EdgeS001G000082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676023111056 : Int) * 68719476736 = (104751444441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P05AtanPositive.hi) = q11EdgeS001G000082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P05 : EV := ⟨⟨((-423190731569 : Rat) / 549755813888), ((-846381463135 : Rat) / 1099511627776)⟩, ⟨((936015221917 : Rat) / 2199023255552), ((936015221919 : Rat) / 2199023255552)⟩, ⟨((838011555527 : Rat) / 549755813888), ((104751444441 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G000082P05AtU_exact : edge q11EdgeS001G000082P05U q11EdgeS001G000082Y = q11EdgeS001G000082P05 := by
  refine q11Edge082_exact q11EdgeS001G000082P05U q11EdgeS001G000082Y q11EdgeS001G000082P05LogArgument q11EdgeS001G000082P05AtanArgument q11EdgeS001G000082P05LogValue q11EdgeS001G000082P05AtanValue q11EdgeS001G000082P05
    q11EdgeS001G000082P05LogArgument_exact q11EdgeS001G000082P05AtanArgument_exact q11EdgeS001G000082P05LogValue_exact q11EdgeS001G000082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P05U = N3.frac (956506331580010803533) (625603461197804522500) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (625603461197804522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625603461197804522499 rfl
  have hInt18 : (0 : Int) * 625603461197804522500 ≤ (956506331580010803533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956506331580010803533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P05LogValue.lo = N3.frac (936015221917) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G000082P05LogValue.hi = N3.frac (936015221919) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936015221917 : Int) * (2199023255552 : Int) = (936015221917 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.lo) = N3.frac (936015221917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936015221919 : Int) * (2199023255552 : Int) = (936015221919 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.hi) = N3.frac (936015221919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P05AtanValue.lo = N3.frac (838011555527) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G000082P05AtanValue.hi = N3.frac (104751444441) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936015221917 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263008033635 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263008033635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275143311985559082100571766784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956506331580010803533 : Int) * (-1263008033635 : Int) * (275143311985559082100571766784000 : Int) = (-241615036201659349528454128166491 : Int) * 625603461197804522500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.lo) - (1 : Rat))) = N3.frac (-241615036201659349528454128166491) (275143311985559082100571766784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (838011555527 : Int) * (2149557124887180328910716928 : Int) = (232932555224703778179609375 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.lo) = N3.frac (232932555224703778179609375) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275143311985559082100571766784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275143311985559082100571766784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-241615036201659349528454128166491 : Int) * 2149557124887180328910716928 + (232932555224703778179609375 : Int) * 275143311985559082100571766784000) * (275143311985559082100571766784000 : Int) = (-211799669132897265921464128166491 : Int) * 275143311985559082100571766784000 * 2149557124887180328910716928 := rfl
  have hBridge57 : ((q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.lo)) = N3.frac (-211799669132897265921464128166491) (275143311985559082100571766784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936015221919 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263008033633 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263008033633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (956506331580010803533 : Int) * (-1263008033633 : Int) * (1375716559927795410502858833920000 : Int) = (-1208075181006383734979110619225389 : Int) * 625603461197804522500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1208075181006383734979110619225389) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268694640610897541113839616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (104751444441 : Int) * (268694640610897541113839616 : Int) = (29116569403122717102890625 : Int) * 250241384479121809 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.hi) = N3.frac (29116569403122717102890625) (268694640610897541113839616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268694640610897541113839616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1208075181006383734979110619225389 : Int) * 268694640610897541113839616 + (29116569403122717102890625 : Int) * 1375716559927795410502858833920000) * (1375716559927795410502858833920000 : Int) = (-1058998345662395423412310619225389 : Int) * 1375716559927795410502858833920000 * 268694640610897541113839616 := rfl
  have hBridge77 : ((q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.hi)) = N3.frac (-1058998345662395423412310619225389) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275143311985559082100571766784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-846381463138 : Int) * 275143311985559082100571766784000 ≤ (-211799669132897265921464128166491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242612510937242299484419060137984 rfl
  have hInt80 : (-211799669132897265921464128166491 : Int) * 1099511627776 < ((-846381463138 : Int)+1) * 275143311985559082100571766784000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32530801048316782616152706646015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.lo))) = N3.frac (-846381463138) 1099511627776 := root129_rdn_cert (-846381463138 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375716559927795410502858833920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-846381463135 : Int)-1) * 1375716559927795410502858833920000 < (-1058998345662395423412310619225389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 760605108833012022234446756315135 rfl
  have hInt84 : (-1058998345662395423412310619225389 : Int) * 1099511627776 ≤ (-846381463135 : Int) * 1375716559927795410502858833920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615111451094783388268412077604864 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.hi))) = N3.frac (-846381463135) 1099511627776 := root129_rup_cert (-846381463135 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P05.g.lo = N3.frac (-423190731569) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-846381463138 : Int) * 549755813888 = (-423190731569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.lo))) = q11EdgeS001G000082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P05.g.hi = N3.frac (-846381463135) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-846381463135 : Int) * 1099511627776 = (-846381463135 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P05AtanValue.hi))) = q11EdgeS001G000082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P05.l.lo = N3.frac (936015221917) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936015221917 : Int) * 2199023255552 = (936015221917 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.lo) = q11EdgeS001G000082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P05.l.hi = N3.frac (936015221919) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936015221919 : Int) * 2199023255552 = (936015221919 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P05LogValue.hi) = q11EdgeS001G000082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P05.a.lo = N3.frac (838011555527) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838011555527 : Int) * 549755813888 = (838011555527 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G000082P05AtanValue.lo = q11EdgeS001G000082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P05.a.hi = N3.frac (104751444441) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (104751444441 : Int) * 68719476736 = (104751444441 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G000082P05AtanValue.hi = q11EdgeS001G000082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P05_exact : edge (q11EdgeS001G000082X - pinnedEdge 5) q11EdgeS001G000082Y = q11EdgeS001G000082P05 := by
  rw [q11EdgeS001G000082P05U_exact]
  exact q11EdgeS001G000082P05AtU_exact

end Li2Lean.P0.Q11Data
end
