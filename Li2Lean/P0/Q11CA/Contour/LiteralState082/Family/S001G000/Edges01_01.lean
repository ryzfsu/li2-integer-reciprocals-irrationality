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
def q11EdgeS001G000082P01U : Rat := ((1269308062178913064783 : Rat) / 625603461197804522500)
def q11EdgeS001G000082P01LogArgument : Rat := ((1613120838504516620360796495842045954837089 : Rat) / 391379690662672908794031374121453006250000)
def q11EdgeS001G000082P01AtanArgument : Rat := ((1269308062178913064783 : Rat) / 44473382962500000000)
theorem q11EdgeS001G000082P01U_exact : q11EdgeS001G000082X - pinnedEdge 1 = q11EdgeS001G000082P01U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (12 : Int) * 1251206922395609045000) * (625603461197804522500 : Int) = (1269308062178913064783 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 1) = N3.frac (1269308062178913064783) (625603461197804522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P01U = N3.frac (1269308062178913064783) (625603461197804522500) := rfl
  have hInt9 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269308062178913064783 : Int) * 625603461197804522500 = (1269308062178913064783 : Int) * 625603461197804522500 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 1) = q11EdgeS001G000082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P01LogArgument_exact : q11EdgeS001G000082P01U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P01LogArgument := by
  have hBridge1 : q11EdgeS001G000082P01U = N3.frac (1269308062178913064783) (625603461197804522500) := rfl
  have hInt2 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269308062178913064783 : Int) * (1269308062178913064783 : Int) * (391379690662672908794031374121453006250000 : Int) = (1611142956712387435084390245842045954837089 : Int) * 625603461197804522500 * 625603461197804522500 := rfl
  have hBridge6 : (q11EdgeS001G000082P01U * q11EdgeS001G000082P01U) = N3.frac (1611142956712387435084390245842045954837089) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01U ^ 2) = (q11EdgeS001G000082P01U * q11EdgeS001G000082P01U) := pow_two q11EdgeS001G000082P01U
  have hBridge8 : (q11EdgeS001G000082P01U ^ 2) = N3.frac (1611142956712387435084390245842045954837089) (391379690662672908794031374121453006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1611142956712387435084390245842045954837089 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 391379690662672908794031374121453006250000) * (391379690662672908794031374121453006250000 : Int) = (1613120838504516620360796495842045954837089 : Int) * 391379690662672908794031374121453006250000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P01U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (1613120838504516620360796495842045954837089) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P01LogArgument = N3.frac (1613120838504516620360796495842045954837089) (391379690662672908794031374121453006250000) := rfl
  have hInt23 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1613120838504516620360796495842045954837089 : Int) * 391379690662672908794031374121453006250000 = (1613120838504516620360796495842045954837089 : Int) * 391379690662672908794031374121453006250000 := rfl
  have hBridge26 : ((q11EdgeS001G000082P01U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P01AtanArgument_exact : q11EdgeS001G000082P01U / q11EdgeS001G000082Y = q11EdgeS001G000082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P01U = N3.frac (1269308062178913064783) (625603461197804522500) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269308062178913064783 : Int) * 250241384479121809 * (44473382962500000000 : Int) = (1269308062178913064783 : Int) * 625603461197804522500 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P01U / q11EdgeS001G000082Y) = N3.frac (1269308062178913064783) (44473382962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P01AtanArgument = N3.frac (1269308062178913064783) (44473382962500000000) := rfl
  have hInt10 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269308062178913064783 : Int) * 44473382962500000000 = (1269308062178913064783 : Int) * 44473382962500000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P01U / q11EdgeS001G000082Y) = q11EdgeS001G000082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P01LogK : Int := 2
def q11EdgeS001G000082P01LogDown : Rat := ((566472009553 : Rat) / 549755813888)
def q11EdgeS001G000082P01LogUp : Rat := ((1132944019107 : Rat) / 1099511627776)
def q11EdgeS001G000082P01LogY : Rat := ((16716195665 : Rat) / 1116227823441)
theorem q11EdgeS001G000082P01LogK_exact : logRed q11EdgeS001G000082P01LogArgument = q11EdgeS001G000082P01LogK := by
  have hBridge1 : q11EdgeS001G000082P01LogArgument = N3.frac (1613120838504516620360796495842045954837089) (391379690662672908794031374121453006250000) := rfl
  have hInt2 : (391379690662672908794031374121453006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-40205736450908240939373373360488051594191 : Int) * 1613120838504516620360796495842045954837089 + (165713022018508879273991826882431879720823 : Int) * 391379690662672908794031374121453006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P01LogArgument.num = (1613120838504516620360796495842045954837089 : Int) ∧ q11EdgeS001G000082P01LogArgument.den = (391379690662672908794031374121453006250000 : Nat) := N3.canonical hInt2 (-40205736450908240939373373360488051594191) (165713022018508879273991826882431879720823) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1613120838504516620360796495842045954837089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1613120838504516620360796495842045954837089 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1613120838504516620360796495842045954837089 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391379690662672908794031374121453006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391379690662672908794031374121453006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391379690662672908794031374121453006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1613120838504516620360796495842045954837089 : Int) * 1 * (1565518762650691635176125496485812025000000 : Int) = (1613120838504516620360796495842045954837089 : Int) * 391379690662672908794031374121453006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P01LogArgument / pow2z (2 : Int)) = N3.frac (1613120838504516620360796495842045954837089) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1613120838504516620360796495842045954837089 : Int) * 3 ≤ (4 : Int) * 1565518762650691635176125496485812025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1422712535089216679622112498417110235488733 rfl
  have hBridge42 : (q11EdgeS001G000082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt45 : (2 : Int) * 1565518762650691635176125496485812025000000 ≤ (1613120838504516620360796495842045954837089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1708324990212166590730138494554513814511267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G000082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1613120838504516620360796495842045954837089 : Int) - (Nat.log2 391379690662672908794031374121453006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G000082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G000082P01LogDown_exact : rdn (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK) = q11EdgeS001G000082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogArgument = N3.frac (1613120838504516620360796495842045954837089) (391379690662672908794031374121453006250000) := rfl
  have hInt10 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1613120838504516620360796495842045954837089 : Int) * 1 * (1565518762650691635176125496485812025000000 : Int) = (1613120838504516620360796495842045954837089 : Int) * 391379690662672908794031374121453006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK) = N3.frac (1613120838504516620360796495842045954837089) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565518762650691635176125496485812025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132944019106 : Int) * 1565518762650691635176125496485812025000000 ≤ (1613120838504516620360796495842045954837089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160423653850873393489208875599357637384064 rfl
  have hInt18 : (1613120838504516620360796495842045954837089 : Int) * 1099511627776 < ((1132944019106 : Int)+1) * 1565518762650691635176125496485812025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405095108799818241686916620886454387615935 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK)) = N3.frac (1132944019106) 1099511627776 := root129_rdn_cert (1132944019106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P01LogDown = N3.frac (566472009553) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132944019106 : Int) * 549755813888 = (566472009553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK)) = q11EdgeS001G000082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P01LogUp_exact : rup (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK) = q11EdgeS001G000082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogArgument = N3.frac (1613120838504516620360796495842045954837089) (391379690662672908794031374121453006250000) := rfl
  have hInt10 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1613120838504516620360796495842045954837089 : Int) * 1 * (1565518762650691635176125496485812025000000 : Int) = (1613120838504516620360796495842045954837089 : Int) * 391379690662672908794031374121453006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK) = N3.frac (1613120838504516620360796495842045954837089) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565518762650691635176125496485812025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132944019107 : Int)-1) * 1565518762650691635176125496485812025000000 < (1613120838504516620360796495842045954837089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160423653850873393489208875599357637384063 rfl
  have hInt18 : (1613120838504516620360796495842045954837089 : Int) * 1099511627776 ≤ (1132944019107 : Int) * 1565518762650691635176125496485812025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1405095108799818241686916620886454387615936 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK)) = N3.frac (1132944019107) 1099511627776 := root129_rup_cert (1132944019107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P01LogUp = N3.frac (1132944019107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132944019107 : Int) * 1099511627776 = (1132944019107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P01LogArgument / pow2z q11EdgeS001G000082P01LogK)) = q11EdgeS001G000082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P01LogY_exact : logCoordinate q11EdgeS001G000082P01LogDown = q11EdgeS001G000082P01LogY := by
  have hBridge1 : q11EdgeS001G000082P01LogDown = N3.frac (566472009553) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566472009553 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16716195665 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P01LogDown - (1 : Rat)) = N3.frac (16716195665) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566472009553 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116227823441 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P01LogDown + (1 : Rat)) = N3.frac (1116227823441) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16716195665 : Int) * 549755813888 * (1116227823441 : Int) = (16716195665 : Int) * 549755813888 * (1116227823441 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P01LogDown - (1 : Rat)) / (q11EdgeS001G000082P01LogDown + (1 : Rat))) = N3.frac (16716195665) (1116227823441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P01LogDown = ((q11EdgeS001G000082P01LogDown - (1 : Rat)) / (q11EdgeS001G000082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P01LogDown = N3.frac (16716195665) (1116227823441) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt23 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16716195665 : Int) * 1116227823441 = (16716195665 : Int) * 1116227823441 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P01LogDown = q11EdgeS001G000082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P01LogH0 : Rat := ((77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884 : Rat) / 77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959)
def q11EdgeS001G000082P01LogH1 : Rat := ((20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493 : Rat) / 61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239)
def q11EdgeS001G000082P01LogH2 : Rat := ((49654213770439314102945317313173381821842736379822874700628076780324595744 : Rat) / 248231297215129227110672702253821236194132692542617876140140417812831995595)
def q11EdgeS001G000082P01LogH3 : Rat := ((5693227874577563561315955650066175893689573813757 : Rat) / 39845643514225816432867601077595854634357549911599)
def q11EdgeS001G000082P01LogH4 : Rat := ((507708332327398149741308 : Rat) / 4568536697354051653295097)
def q11EdgeS001G000082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P01LogP1 : Rat := ((279431197510564792225 : Rat) / 1245964553823832269080481)
def q11EdgeS001G000082P01LogP2 : Rat := ((78081794142188271335652493709757420450625 : Rat) / 1552427669385421419462374067958280050689255191361)
def q11EdgeS001G000082P01LogP3 : Rat := ((21818489240925071861443741954671825261875839975650318996390625 : Rat) / 1934269848429578393070176900679126515798436565267152281611483775164924641)
def q11EdgeS001G000082P01LogP4 : Rat := ((6096766576463066643510550244284285974714340262667563941508525200975274978062890625 : Rat) / 2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321)
def q11EdgeS001G000082P01LogP5 : Rat := ((1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625 : Rat) / 3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401)
def q11EdgeS001G000082P01LogP6 : Rat := ((476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625 : Rat) / 3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881)
theorem q11EdgeS001G000082P01LogH6_exact : hsum (q11EdgeS001G000082P01LogY ^ 2) 6 0 = q11EdgeS001G000082P01LogH6 := by
  have hBridge1 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt2 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge6 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge8 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P01LogH5_exact : hsum (q11EdgeS001G000082P01LogY ^ 2) 5 1 = q11EdgeS001G000082P01LogH5 := by
  have hBridge1 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt2 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge6 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge8 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (279431197510564792225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1245964553823832269080481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH6)) = q11EdgeS001G000082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 5 0 q11EdgeS001G000082P01LogH6 q11EdgeS001G000082P01LogH5 q11EdgeS001G000082P01LogH6_exact hBridge32
theorem q11EdgeS001G000082P01LogH4_exact : hsum (q11EdgeS001G000082P01LogY ^ 2) 4 2 = q11EdgeS001G000082P01LogH4 := by
  have hBridge1 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt2 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge6 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge8 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogH4 = N3.frac (507708332327398149741308) (4568536697354051653295097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13705610092062154959885291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (279431197510564792225 : Int) * (1 : Int) * (13705610092062154959885291 : Int) = (279431197510564792225 : Int) * 1245964553823832269080481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH5) = N3.frac (279431197510564792225) (13705610092062154959885291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13705610092062154959885291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4568536697354051653295097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13705610092062154959885291 + (279431197510564792225 : Int) * 9) * (4568536697354051653295097 : Int) = (507708332327398149741308 : Int) * 9 * 13705610092062154959885291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH5)) = N3.frac (507708332327398149741308) (4568536697354051653295097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4568536697354051653295097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4568536697354051653295097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (507708332327398149741308 : Int) * 4568536697354051653295097 = (507708332327398149741308 : Int) * 4568536697354051653295097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH5)) = q11EdgeS001G000082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 4 1 q11EdgeS001G000082P01LogH5 q11EdgeS001G000082P01LogH4 q11EdgeS001G000082P01LogH5_exact hBridge32
theorem q11EdgeS001G000082P01LogH3_exact : hsum (q11EdgeS001G000082P01LogY ^ 2) 3 3 = q11EdgeS001G000082P01LogH3 := by
  have hBridge1 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt2 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge6 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge8 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogH3 = N3.frac (5693227874577563561315955650066175893689573813757) (39845643514225816432867601077595854634357549911599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P01LogH4 = N3.frac (507708332327398149741308) (4568536697354051653295097) := rfl
  have hInt19 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4568536697354051653295097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5692234787746545204695371582513693519193935701657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (279431197510564792225 : Int) * (507708332327398149741308 : Int) * (5692234787746545204695371582513693519193935701657 : Int) = (141869547288336660083438221783196356519730300 : Int) * 1245964553823832269080481 * 4568536697354051653295097 := rfl
  have hBridge23 : ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH4) = N3.frac (141869547288336660083438221783196356519730300) (5692234787746545204695371582513693519193935701657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5692234787746545204695371582513693519193935701657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39845643514225816432867601077595854634357549911599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5692234787746545204695371582513693519193935701657 + (141869547288336660083438221783196356519730300 : Int) * 7) * (39845643514225816432867601077595854634357549911599 : Int) = (5693227874577563561315955650066175893689573813757 : Int) * 7 * 5692234787746545204695371582513693519193935701657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH4)) = N3.frac (5693227874577563561315955650066175893689573813757) (39845643514225816432867601077595854634357549911599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39845643514225816432867601077595854634357549911599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39845643514225816432867601077595854634357549911599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5693227874577563561315955650066175893689573813757 : Int) * 39845643514225816432867601077595854634357549911599 = (5693227874577563561315955650066175893689573813757 : Int) * 39845643514225816432867601077595854634357549911599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH4)) = q11EdgeS001G000082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 3 2 q11EdgeS001G000082P01LogH4 q11EdgeS001G000082P01LogH3 q11EdgeS001G000082P01LogH4_exact hBridge32
theorem q11EdgeS001G000082P01LogH2_exact : hsum (q11EdgeS001G000082P01LogY ^ 2) 2 4 = q11EdgeS001G000082P01LogH2 := by
  have hBridge1 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt2 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge6 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge8 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogH2 = N3.frac (49654213770439314102945317313173381821842736379822874700628076780324595744) (248231297215129227110672702253821236194132692542617876140140417812831995595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P01LogH3 = N3.frac (5693227874577563561315955650066175893689573813757) (39845643514225816432867601077595854634357549911599) := rfl
  have hInt19 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39845643514225816432867601077595854634357549911599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49646259443025845422134540450764247238826538508523575228028083562566399119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (279431197510564792225 : Int) * (5693227874577563561315955650066175893689573813757 : Int) * (49646259443025845422134540450764247238826538508523575228028083562566399119 : Int) = (1590865482693736162155372481826916603239574259859894519998643551639325 : Int) * 1245964553823832269080481 * 39845643514225816432867601077595854634357549911599 := rfl
  have hBridge23 : ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH3) = N3.frac (1590865482693736162155372481826916603239574259859894519998643551639325) (49646259443025845422134540450764247238826538508523575228028083562566399119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49646259443025845422134540450764247238826538508523575228028083562566399119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (248231297215129227110672702253821236194132692542617876140140417812831995595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49646259443025845422134540450764247238826538508523575228028083562566399119 + (1590865482693736162155372481826916603239574259859894519998643551639325 : Int) * 5) * (248231297215129227110672702253821236194132692542617876140140417812831995595 : Int) = (49654213770439314102945317313173381821842736379822874700628076780324595744 : Int) * 5 * 49646259443025845422134540450764247238826538508523575228028083562566399119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH3)) = N3.frac (49654213770439314102945317313173381821842736379822874700628076780324595744) (248231297215129227110672702253821236194132692542617876140140417812831995595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (248231297215129227110672702253821236194132692542617876140140417812831995595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (248231297215129227110672702253821236194132692542617876140140417812831995595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49654213770439314102945317313173381821842736379822874700628076780324595744 : Int) * 248231297215129227110672702253821236194132692542617876140140417812831995595 = (49654213770439314102945317313173381821842736379822874700628076780324595744 : Int) * 248231297215129227110672702253821236194132692542617876140140417812831995595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH3)) = q11EdgeS001G000082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 2 3 q11EdgeS001G000082P01LogH3 q11EdgeS001G000082P01LogH2 q11EdgeS001G000082P01LogH3_exact hBridge32
theorem q11EdgeS001G000082P01LogH1_exact : hsum (q11EdgeS001G000082P01LogY ^ 2) 1 5 = q11EdgeS001G000082P01LogH1 := by
  have hBridge1 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt2 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge6 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge8 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogH1 = N3.frac (20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493) (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P01LogH2 = N3.frac (49654213770439314102945317313173381821842736379822874700628076780324595744) (248231297215129227110672702253821236194132692542617876140140417812831995595) := rfl
  have hInt19 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (248231297215129227110672702253821236194132692542617876140140417812831995595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (279431197510564792225 : Int) * (49654213770439314102945317313173381821842736379822874700628076780324595744 : Int) * (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) = (2774987283063886818489014698861330029110523903527816238393446970072478187126959952418495858080 : Int) * 1245964553823832269080481 * 248231297215129227110672702253821236194132692542617876140140417812831995595 := rfl
  have hBridge23 : ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH2) = N3.frac (2774987283063886818489014698861330029110523903527816238393446970072478187126959952418495858080) (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 + (2774987283063886818489014698861330029110523903527816238393446970072478187126959952418495858080 : Int) * 3) * (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) = (20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493 : Int) * 3 * 61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH2)) = N3.frac (20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493) (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493 : Int) * 61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 = (20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493 : Int) * 61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH2)) = q11EdgeS001G000082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 1 4 q11EdgeS001G000082P01LogH2 q11EdgeS001G000082P01LogH1 q11EdgeS001G000082P01LogH2_exact hBridge32
theorem q11EdgeS001G000082P01LogH0_exact : hsum (q11EdgeS001G000082P01LogY ^ 2) 0 6 = q11EdgeS001G000082P01LogH0 := by
  have hBridge1 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt2 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge6 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge8 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P01LogH0 = N3.frac (77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884) (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P01LogH1 = N3.frac (20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493) (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239) := rfl
  have hInt19 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (279431197510564792225 : Int) * (20621934819267036229199555036229334052545842135292618682195972004730987593561139309807177622023493 : Int) * (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) = (5762411941532600462444165294793759475950627853226037505723909242912009279588332047748769321659619758513215287613741925 : Int) * 1245964553823832269080481 * 61857479495951917027143198064591418167550194834167272597872735673282745346122037049564277378496239 := rfl
  have hBridge23 : ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH1) = N3.frac (5762411941532600462444165294793759475950627853226037505723909242912009279588332047748769321659619758513215287613741925) (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 + (5762411941532600462444165294793759475950627853226037505723909242912009279588332047748769321659619758513215287613741925 : Int) * 1) * (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) = (77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884 : Int) * 1 * 77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH1)) = N3.frac (77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884) (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884 : Int) * 77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 = (77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884 : Int) * 77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P01LogY ^ 2) * q11EdgeS001G000082P01LogH1)) = q11EdgeS001G000082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 0 5 q11EdgeS001G000082P01LogH1 q11EdgeS001G000082P01LogH0 q11EdgeS001G000082P01LogH1_exact hBridge32
theorem q11EdgeS001G000082P01LogP0_exact : (q11EdgeS001G000082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P01LogP0 := by
  have hBridge1 : q11EdgeS001G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P01LogP1_exact : (q11EdgeS001G000082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P01LogP1 := by
  have hBridge1 : q11EdgeS001G000082P01LogP1 = N3.frac (279431197510564792225) (1245964553823832269080481) := rfl
  have hBridge2 : q11EdgeS001G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt4 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge8 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge10 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (279431197510564792225 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1 * 1245964553823832269080481 := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogP0 * (q11EdgeS001G000082P01LogY ^ 2)) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279431197510564792225 : Int) * 1245964553823832269080481 = (279431197510564792225 : Int) * 1245964553823832269080481 := rfl
  have hBridge19 : (q11EdgeS001G000082P01LogP0 * (q11EdgeS001G000082P01LogY ^ 2)) = q11EdgeS001G000082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 0 q11EdgeS001G000082P01LogP0 q11EdgeS001G000082P01LogP1 q11EdgeS001G000082P01LogP0_exact hBridge19
theorem q11EdgeS001G000082P01LogP2_exact : (q11EdgeS001G000082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P01LogP2 := by
  have hBridge1 : q11EdgeS001G000082P01LogP2 = N3.frac (78081794142188271335652493709757420450625) (1552427669385421419462374067958280050689255191361) := rfl
  have hBridge2 : q11EdgeS001G000082P01LogP1 = N3.frac (279431197510564792225) (1245964553823832269080481) := rfl
  have hBridge3 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt4 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge8 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge10 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge9.trans hBridge8
  have hInt11 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1552427669385421419462374067958280050689255191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (279431197510564792225 : Int) * (279431197510564792225 : Int) * (1552427669385421419462374067958280050689255191361 : Int) = (78081794142188271335652493709757420450625 : Int) * 1245964553823832269080481 * 1245964553823832269080481 := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogP1 * (q11EdgeS001G000082P01LogY ^ 2)) = N3.frac (78081794142188271335652493709757420450625) (1552427669385421419462374067958280050689255191361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1552427669385421419462374067958280050689255191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1552427669385421419462374067958280050689255191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78081794142188271335652493709757420450625 : Int) * 1552427669385421419462374067958280050689255191361 = (78081794142188271335652493709757420450625 : Int) * 1552427669385421419462374067958280050689255191361 := rfl
  have hBridge19 : (q11EdgeS001G000082P01LogP1 * (q11EdgeS001G000082P01LogY ^ 2)) = q11EdgeS001G000082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 1 q11EdgeS001G000082P01LogP1 q11EdgeS001G000082P01LogP2 q11EdgeS001G000082P01LogP1_exact hBridge19
theorem q11EdgeS001G000082P01LogP3_exact : (q11EdgeS001G000082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P01LogP3 := by
  have hBridge1 : q11EdgeS001G000082P01LogP3 = N3.frac (21818489240925071861443741954671825261875839975650318996390625) (1934269848429578393070176900679126515798436565267152281611483775164924641) := rfl
  have hBridge2 : q11EdgeS001G000082P01LogP2 = N3.frac (78081794142188271335652493709757420450625) (1552427669385421419462374067958280050689255191361) := rfl
  have hBridge3 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt4 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge8 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge10 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge9.trans hBridge8
  have hInt11 : (1552427669385421419462374067958280050689255191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1934269848429578393070176900679126515798436565267152281611483775164924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78081794142188271335652493709757420450625 : Int) * (279431197510564792225 : Int) * (1934269848429578393070176900679126515798436565267152281611483775164924641 : Int) = (21818489240925071861443741954671825261875839975650318996390625 : Int) * 1552427669385421419462374067958280050689255191361 * 1245964553823832269080481 := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogP2 * (q11EdgeS001G000082P01LogY ^ 2)) = N3.frac (21818489240925071861443741954671825261875839975650318996390625) (1934269848429578393070176900679126515798436565267152281611483775164924641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1934269848429578393070176900679126515798436565267152281611483775164924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1934269848429578393070176900679126515798436565267152281611483775164924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21818489240925071861443741954671825261875839975650318996390625 : Int) * 1934269848429578393070176900679126515798436565267152281611483775164924641 = (21818489240925071861443741954671825261875839975650318996390625 : Int) * 1934269848429578393070176900679126515798436565267152281611483775164924641 := rfl
  have hBridge19 : (q11EdgeS001G000082P01LogP2 * (q11EdgeS001G000082P01LogY ^ 2)) = q11EdgeS001G000082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 2 q11EdgeS001G000082P01LogP2 q11EdgeS001G000082P01LogP3 q11EdgeS001G000082P01LogP2_exact hBridge19
theorem q11EdgeS001G000082P01LogP4_exact : (q11EdgeS001G000082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P01LogP4 := by
  have hBridge1 : q11EdgeS001G000082P01LogP4 = N3.frac (6096766576463066643510550244284285974714340262667563941508525200975274978062890625) (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321) := rfl
  have hBridge2 : q11EdgeS001G000082P01LogP3 = N3.frac (21818489240925071861443741954671825261875839975650318996390625) (1934269848429578393070176900679126515798436565267152281611483775164924641) := rfl
  have hBridge3 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt4 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge8 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge10 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge9.trans hBridge8
  have hInt11 : (1934269848429578393070176900679126515798436565267152281611483775164924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21818489240925071861443741954671825261875839975650318996390625 : Int) * (279431197510564792225 : Int) * (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 : Int) = (6096766576463066643510550244284285974714340262667563941508525200975274978062890625 : Int) * 1934269848429578393070176900679126515798436565267152281611483775164924641 * 1245964553823832269080481 := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogP3 * (q11EdgeS001G000082P01LogY ^ 2)) = N3.frac (6096766576463066643510550244284285974714340262667563941508525200975274978062890625) (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6096766576463066643510550244284285974714340262667563941508525200975274978062890625 : Int) * 2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 = (6096766576463066643510550244284285974714340262667563941508525200975274978062890625 : Int) * 2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 := rfl
  have hBridge19 : (q11EdgeS001G000082P01LogP3 * (q11EdgeS001G000082P01LogY ^ 2)) = q11EdgeS001G000082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 3 q11EdgeS001G000082P01LogP3 q11EdgeS001G000082P01LogP4 q11EdgeS001G000082P01LogP3_exact hBridge19
theorem q11EdgeS001G000082P01LogP5_exact : (q11EdgeS001G000082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P01LogP5 := by
  have hBridge1 : q11EdgeS001G000082P01LogP5 = N3.frac (1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625) (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401) := rfl
  have hBridge2 : q11EdgeS001G000082P01LogP4 = N3.frac (6096766576463066643510550244284285974714340262667563941508525200975274978062890625) (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321) := rfl
  have hBridge3 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt4 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge8 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge10 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge9.trans hBridge8
  have hInt11 : (2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6096766576463066643510550244284285974714340262667563941508525200975274978062890625 : Int) * (279431197510564792225 : Int) * (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 : Int) = (1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625 : Int) * 2410031668673451312745838885633431876657799798733789841475561130127899169329430014918088729032321 * 1245964553823832269080481 := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogP4 * (q11EdgeS001G000082P01LogY ^ 2)) = N3.frac (1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625) (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625 : Int) * 3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 = (1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625 : Int) * 3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 := rfl
  have hBridge19 : (q11EdgeS001G000082P01LogP4 * (q11EdgeS001G000082P01LogY ^ 2)) = q11EdgeS001G000082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 4 q11EdgeS001G000082P01LogP4 q11EdgeS001G000082P01LogP5 q11EdgeS001G000082P01LogP4_exact hBridge19
theorem q11EdgeS001G000082P01LogP6_exact : (q11EdgeS001G000082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P01LogP6 := by
  have hBridge1 : q11EdgeS001G000082P01LogP6 = N3.frac (476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625) (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881) := rfl
  have hBridge2 : q11EdgeS001G000082P01LogP5 = N3.frac (1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625) (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401) := rfl
  have hBridge3 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hInt4 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge8 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge10 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge9.trans hBridge8
  have hInt11 : (3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1703626785403461098843115533119292668273169295175000545186581890656388876826379905160749309936025390625 : Int) * (279431197510564792225 : Int) * (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 : Int) = (476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625 : Int) * 3002814032760022726011699723515218174616806204751424001433936181597838695455880646467902745596568701130158882767599226401 * 1245964553823832269080481 := rfl
  have hBridge15 : (q11EdgeS001G000082P01LogP5 * (q11EdgeS001G000082P01LogY ^ 2)) = N3.frac (476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625) (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625 : Int) * 3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 = (476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625 : Int) * 3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 := rfl
  have hBridge19 : (q11EdgeS001G000082P01LogP5 * (q11EdgeS001G000082P01LogY ^ 2)) = q11EdgeS001G000082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01LogY ^ 2) 5 q11EdgeS001G000082P01LogP5 q11EdgeS001G000082P01LogP6 q11EdgeS001G000082P01LogP5_exact hBridge19
def q11EdgeS001G000082P01LogPositive : QI := ⟨((389295238135 : Rat) / 274877906944), ((778590476271 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082P01LogPositive_exact : logPos q11EdgeS001G000082P01LogArgument q11EdgeS001G000082P01LogK = q11EdgeS001G000082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P01LogArgument q11EdgeS001G000082P01LogK q11EdgeS001G000082P01LogDown q11EdgeS001G000082P01LogUp q11EdgeS001G000082P01LogY q11EdgeS001G000082P01LogH0 q11EdgeS001G000082P01LogP6 q11EdgeS001G000082P01LogPositive
    q11EdgeS001G000082P01LogDown_exact q11EdgeS001G000082P01LogUp_exact q11EdgeS001G000082P01LogY_exact q11EdgeS001G000082P01LogH0_exact q11EdgeS001G000082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P01LogDown = N3.frac (566472009553) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G000082P01LogUp = N3.frac (1132944019107) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P01LogY = N3.frac (16716195665) (1116227823441) := rfl
  have hBridge7 : q11EdgeS001G000082P01LogH0 = N3.frac (77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884) (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959) := rfl
  have hBridge8 : q11EdgeS001G000082P01LogP6 = N3.frac (476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625) (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566472009553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566472009552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116227823441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116227823440 rfl
  have hInt15 : (0 : Int) * 1116227823441 ≤ (16716195665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16716195665 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G000082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16716195665 : Int) * (77077989252782115901429403735518726907973976549806442074310085903587438525980524924723919239633589615432591206322660552884 : Int) * (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 : Int) = (1288450749814272995021001766027212949265393440734686103591655865847325947836449640621094430115373106917883298222847978925386024047860 : Int) * 1116227823441 * 77072226840840583300966959570223933148498025921953216036804361994344526516700936592676170470311929995674077991035046810959 := rfl
  have hBridge21 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0) = N3.frac (1288450749814272995021001766027212949265393440734686103591655865847325947836449640621094430115373106917883298222847978925386024047860) (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1288450749814272995021001766027212949265393440734686103591655865847325947836449640621094430115373106917883298222847978925386024047860 : Int) * (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 : Int) = (2576901499628545990042003532054425898530786881469372207183311731694651895672899281242188860230746213835766596445695957850772048095720 : Int) * 1 * 86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) = N3.frac (2576901499628545990042003532054425898530786881469372207183311731694651895672899281242188860230746213835766596445695957850772048095720) (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4176254607330059610944419332270418559273656059352990393895878624697873689047788295522328728378259146685768340250731084092467485140237866206788904450765749521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16716195665 : Int) * (476046472756363118511129867355522564127617386450253257550413014412086766410007753841476430769660744977535259731777587890625 : Int) * (4176254607330059610944419332270418559273656059352990393895878624697873689047788295522328728378259146685768340250731084092467485140237866206788904450765749521 : Int) = (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625 : Int) * 1116227823441 * 3741399846543784170320408249812205694416267339463564417165085049782056169096137576702325271686525324921963239721310275362460351165599687208978881 := rfl
  have hBridge31 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) = N3.frac (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625) (4176254607330059610944419332270418559273656059352990393895878624697873689047788295522328728378259146685768340250731084092467485140237866206788904450765749521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116227823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16716195665 : Int) * (16716195665 : Int) * (1245964553823832269080481 : Int) = (279431197510564792225 : Int) * 1116227823441 * 1116227823441 := rfl
  have hBridge36 : (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) = N3.frac (279431197510564792225) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G000082P01LogY ^ 2) = (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogY) := pow_two q11EdgeS001G000082P01LogY
  have hBridge38 : (q11EdgeS001G000082P01LogY ^ 2) = N3.frac (279431197510564792225) (1245964553823832269080481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1245964553823832269080481 - (279431197510564792225 : Int) * 1) * (1245964553823832269080481 : Int) = (1245685122626321704288256 : Int) * 1 * 1245964553823832269080481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2)) = N3.frac (1245685122626321704288256) (1245964553823832269080481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4176254607330059610944419332270418559273656059352990393895878624697873689047788295522328728378259146685768340250731084092467485140237866206788904450765749521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1245964553823832269080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4175318002976064279259525811812972892834279050924119102624834867601751831729572658871503762113074101607045060014238233413733791361745769781718624711575863296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245685122626321704288256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625 : Int) * 1245964553823832269080481 * (4175318002976064279259525811812972892834279050924119102624834867601751831729572658871503762113074101607045060014238233413733791361745769781718624711575863296 : Int) = (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625 : Int) * 4176254607330059610944419332270418559273656059352990393895878624697873689047788295522328728378259146685768340250731084092467485140237866206788904450765749521 * (1245685122626321704288256 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))) = N3.frac (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625) (4175318002976064279259525811812972892834279050924119102624834867601751831729572658871503762113074101607045060014238233413733791361745769781718624711575863296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4175318002976064279259525811812972892834279050924119102624834867601751831729572658871503762113074101607045060014238233413733791361745769781718624711575863296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625 : Int) * (2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 : Int) = (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625 : Int) * 1 * 4175318002976064279259525811812972892834279050924119102624834867601751831729572658871503762113074101607045060014238233413733791361745769781718624711575863296 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2)))) = N3.frac (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625) (2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G000082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G000082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G000082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G000082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1132944019107 : Int) * 549755813888 - (566472009553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G000082P01LogUp - q11EdgeS001G000082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132944019106 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566472009553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1132944019106 : Int) = (1 : Int) * 1099511627776 * (566472009553 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G000082P01LogUp - q11EdgeS001G000082P01LogDown) / q11EdgeS001G000082P01LogDown) = N3.frac (1) (1132944019106) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2576901499628545990042003532054425898530786881469372207183311731694651895672899281242188860230746213835766596445695957850772048095720 : Int) * 2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 - (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625 : Int) * 86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919) * (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) = (4815011790841106407976983605910288317843028679730476465887158476473131675581631795769527066921695849943989933682721016998734823309351944976967190000965968355 : Int) * 86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 * 2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) = N3.frac (4815011790841106407976983605910288317843028679730476465887158476473131675581631795769527066921695849943989933682721016998734823309351944976967190000965968355) (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G000082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4815011790841106407976983605910288317843028679730476465887158476473131675581631795769527066921695849943989933682721016998734823309351944976967190000965968355 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896) * (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 : Int) = (108557450400377373231584648235444035958554934005812262124800215471801506372436125959440440199002736185091968748244091685773574785207460790169486974464746139941648240800364607 : Int) * 160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) + ((q11EdgeS001G000082P01LogK : Rat) * L2.lo)) = N3.frac (108557450400377373231584648235444035958554934005812262124800215471801506372436125959440440199002736185091968748244091685773574785207460790169486974464746139941648240800364607) (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2576901499628545990042003532054425898530786881469372207183311731694651895672899281242188860230746213835766596445695957850772048095720 : Int) * 2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 + (7957685984228457762821630342940411300279762262158353242016342550474907328266839227381275409231475558714145431112989577441422119140625 : Int) * 86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919) * (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) = (4815011790841106407978209089551859500338503210803289289227401559861504061980902312522300202650248943185006650095742664234776801705743345371893169007313624605 : Int) * 86030164014302503824899200311726505691314241713147035676192189138081852785208795788769072545423362927407236621557532212546312755889919 * 2087659001488032139629762905906486446417139525462059551312417433800875915864786329435751881056537050803522530007119116706866895680872884890859312355787931648 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) = N3.frac (4815011790841106407978209089551859500338503210803289289227401559861504061980902312522300202650248943185006650095742664234776801705743345371893169007313624605) (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132944019106 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4815011790841106407978209089551859500338503210803289289227401559861504061980902312522300202650248943185006650095742664234776801705743345371893169007313624605 : Int) * 1132944019106 + (1 : Int) * 160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896) * (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) = (4815011790982993156488012096340540579059303856143661464363531683945442890073846179101586586180862328405683060302802979126292883408918872093916145064051809821 : Int) * 160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 * 1132944019106 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) + ((q11EdgeS001G000082P01LogUp - q11EdgeS001G000082P01LogDown) / q11EdgeS001G000082P01LogDown)) = N3.frac (4815011790982993156488012096340540579059303856143661464363531683945442890073846179101586586180862328405683060302802979126292883408918872093916145064051809821) (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G000082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4815011790982993156488012096340540579059303856143661464363531683945442890073846179101586586180862328405683060302802979126292883408918872093916145064051809821 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896) * (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 : Int) = (108557450400445030105684631439646406225812270938911428952585999570614309824639078662981907107601799854866405182180586831548082560380964318330443575129810124688196099087599553 : Int) * 160749743114578474751491743754799456374119743460578585451056142402667445521588547366552894841353352911871234810548171986428750967427212136596167051395670736896 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) + ((q11EdgeS001G000082P01LogUp - q11EdgeS001G000082P01LogDown) / q11EdgeS001G000082P01LogDown)) + ((q11EdgeS001G000082P01LogK : Rat) * L2.hi)) = N3.frac (108557450400445030105684631439646406225812270938911428952585999570614309824639078662981907107601799854866405182180586831548082560380964318330443575129810124688196099087599553) (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557180952540 : Int) * 76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 ≤ (108557450400377373231584648235444035958554934005812262124800215471801506372436125959440440199002736185091968748244091685773574785207460790169486974464746139941648240800364607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25211309826645363147228887755591446212808805249159934640902664668936003062472764607706598749053582322796454947437669797823306413170289476958813962060426898815706096868524032 rfl
  have hInt114 : (108557450400377373231584648235444035958554934005812262124800215471801506372436125959440440199002736185091968748244091685773574785207460790169486974464746139941648240800364607 : Int) * 1099511627776 < ((1557180952540 : Int)+1) * 76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51440140861992596691395944280808135874765077550264515971669119542541012204703170835481541567601268118121148931798633525173191202370792970377462593666421101184293903131475967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) + ((q11EdgeS001G000082P01LogK : Rat) * L2.lo))) = N3.frac (1557180952540) 1099511627776 := root129_rdn_cert (1557180952540 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557180952542 : Int)-1) * 76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 < (108557450400445030105684631439646406225812270938911428952585999570614309824639078662981907107601799854866405182180586831548082560380964318330443575129810124688196099087599553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22949378909915831135412391988770550515983453697865224346493633299079727979715069753113565735553466112435316211052818601013913870761654756158643450203249360899972935479984127 rfl
  have hInt118 : (108557450400445030105684631439646406225812270938911428952585999570614309824639078662981907107601799854866405182180586831548082560380964318330443575129810124688196099087599553 : Int) * 1099511627776 ≤ (1557180952542 : Int) * 76651450688637959838624832036399582087573882799424450612571784211477015267175935443188140316654850440917603879236303322996497615541082447336276555726848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53702071778722128703212440047629031571590429101559226266078150912397287287460865690074574581101384328482287668183484721982583744779427691177633105523598639100027064520015872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) + ((q11EdgeS001G000082P01LogUp - q11EdgeS001G000082P01LogDown) / q11EdgeS001G000082P01LogDown)) + ((q11EdgeS001G000082P01LogK : Rat) * L2.hi))) = N3.frac (1557180952542) 1099511627776 := root129_rup_cert (1557180952542 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G000082P01LogPositive.lo = N3.frac (389295238135) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G000082P01LogPositive.hi = N3.frac (778590476271) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557180952540 : Int) * 274877906944 = (389295238135 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) + ((q11EdgeS001G000082P01LogK : Rat) * L2.lo))) = q11EdgeS001G000082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557180952542 : Int) * 549755813888 = (778590476271 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082P01LogY * q11EdgeS001G000082P01LogP6) / ((1 : Rat) - (q11EdgeS001G000082P01LogY ^ 2))))) + ((q11EdgeS001G000082P01LogUp - q11EdgeS001G000082P01LogDown) / q11EdgeS001G000082P01LogDown)) + ((q11EdgeS001G000082P01LogK : Rat) * L2.hi))) = q11EdgeS001G000082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G000082P01LogValue : QI := ⟨((389295238135 : Rat) / 274877906944), ((778590476271 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082P01LogValue_exact : logI q11EdgeS001G000082P01LogArgument = q11EdgeS001G000082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P01LogArgument q11EdgeS001G000082P01LogK q11EdgeS001G000082P01LogPositive q11EdgeS001G000082P01LogValue q11EdgeS001G000082P01LogK_exact q11EdgeS001G000082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P01LogArgument = N3.frac (1613120838504516620360796495842045954837089) (391379690662672908794031374121453006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391379690662672908794031374121453006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391379690662672908794031374121453006249999 rfl
  have hInt7 : (0 : Int) * 391379690662672908794031374121453006250000 < (1613120838504516620360796495842045954837089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1613120838504516620360796495842045954837088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P01LogPositive.lo = N3.frac (389295238135) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G000082P01LogPositive.hi = N3.frac (778590476271) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G000082P01LogValue.lo = N3.frac (389295238135) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G000082P01LogValue.hi = N3.frac (778590476271) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389295238135 : Int) * 274877906944 = (389295238135 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G000082P01LogPositive.lo = q11EdgeS001G000082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778590476271 : Int) * 549755813888 = (778590476271 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G000082P01LogPositive.hi = q11EdgeS001G000082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P01AtanMagnitude : Rat := ((1269308062178913064783 : Rat) / 44473382962500000000)
def q11EdgeS001G000082P01AtanReduced : Rat := ((44473382962500000000 : Rat) / 1269308062178913064783)
def q11EdgeS001G000082P01AtanRatio : Rat := ((44473382962500000000 : Rat) / 1269308062178913064783)
def q11EdgeS001G000082P01AtanDown : Rat := ((300969845 : Rat) / 8589934592)
def q11EdgeS001G000082P01AtanUp : Rat := ((38524140161 : Rat) / 1099511627776)
def q11EdgeS001G000082P01AtanIndex : Nat := 0
theorem q11EdgeS001G000082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P01AtanArgument = q11EdgeS001G000082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P01AtanArgument = N3.frac (1269308062178913064783) (44473382962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt5 : (0 : Int) * 44473382962500000000 ≤ (1269308062178913064783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269308062178913064783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P01AtanMagnitude = N3.frac (1269308062178913064783) (44473382962500000000) := rfl
  have hInt8 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269308062178913064783 : Int) * 44473382962500000000 = (1269308062178913064783 : Int) * 44473382962500000000 := rfl
  have hBridge11 : q11EdgeS001G000082P01AtanArgument = q11EdgeS001G000082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P01AtanMagnitude = q11EdgeS001G000082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P01AtanMagnitude = N3.frac (1269308062178913064783) (44473382962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt5 : (1 : Int) * 44473382962500000000 < (1269308062178913064783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224834679216413064782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (44473382962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 44473382962500000000 * (1269308062178913064783 : Int) = (44473382962500000000 : Int) * 1 * (1269308062178913064783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P01AtanMagnitude) = N3.frac (44473382962500000000) (1269308062178913064783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P01AtanReduced = N3.frac (44473382962500000000) (1269308062178913064783) := rfl
  have hInt14 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (44473382962500000000 : Int) * 1269308062178913064783 = (44473382962500000000 : Int) * 1269308062178913064783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P01AtanMagnitude) = q11EdgeS001G000082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P01AtanIndex_exact : atIdx q11EdgeS001G000082P01AtanReduced = q11EdgeS001G000082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P01AtanReduced = N3.frac (44473382962500000000) (1269308062178913064783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269308062178913064783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269308062178913064782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (44473382962500000000 : Int) * 8 < (1 : Int) * 1269308062178913064783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913520998478913064782 rfl
  have hBridge13 : q11EdgeS001G000082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P01AtanIndex]
theorem q11EdgeS001G000082P01AtanRatio_exact : (q11EdgeS001G000082P01AtanReduced - (q11EdgeS001G000082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P01AtanReduced * ((q11EdgeS001G000082P01AtanIndex : Rat) / 4)) = q11EdgeS001G000082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P01AtanReduced = N3.frac (44473382962500000000) (1269308062178913064783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((44473382962500000000 : Int) * 1 - (0 : Int) * 1269308062178913064783) * (1269308062178913064783 : Int) = (44473382962500000000 : Int) * 1269308062178913064783 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P01AtanReduced - ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (44473382962500000000) (1269308062178913064783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44473382962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269308062178913064783 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P01AtanReduced * ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P01AtanReduced * ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (44473382962500000000 : Int) * 1 * (1269308062178913064783 : Int) = (44473382962500000000 : Int) * 1269308062178913064783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P01AtanReduced - ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P01AtanReduced * ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (44473382962500000000) (1269308062178913064783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P01AtanRatio = N3.frac (44473382962500000000) (1269308062178913064783) := rfl
  have hInt35 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269308062178913064783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (44473382962500000000 : Int) * 1269308062178913064783 = (44473382962500000000 : Int) * 1269308062178913064783 := rfl
  have hBridge38 : ((q11EdgeS001G000082P01AtanReduced - ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P01AtanReduced * ((q11EdgeS001G000082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P01AtanDown_exact : rdn q11EdgeS001G000082P01AtanRatio = q11EdgeS001G000082P01AtanDown := by
  have hBridge1 : q11EdgeS001G000082P01AtanRatio = N3.frac (44473382962500000000) (1269308062178913064783) := rfl
  have hInt2 : 0 < (1269308062178913064783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38524140160 : Int) * 1269308062178913064783 ≤ (44473382962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205358262244548014720 rfl
  have hInt4 : (44473382962500000000 : Int) * 1099511627776 < ((38524140160 : Int)+1) * 1269308062178913064783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063949799934365050062 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P01AtanRatio) = N3.frac (38524140160) 1099511627776 := root129_rdn_cert (38524140160 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38524140160 : Int) * 8589934592 = (300969845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P01AtanRatio) = q11EdgeS001G000082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P01AtanUp_exact : rup q11EdgeS001G000082P01AtanRatio = q11EdgeS001G000082P01AtanUp := by
  have hBridge1 : q11EdgeS001G000082P01AtanRatio = N3.frac (44473382962500000000) (1269308062178913064783) := rfl
  have hInt2 : 0 < (1269308062178913064783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38524140161 : Int)-1) * 1269308062178913064783 < (44473382962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205358262244548014719 rfl
  have hInt4 : (44473382962500000000 : Int) * 1099511627776 ≤ (38524140161 : Int) * 1269308062178913064783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1063949799934365050063 rfl
  have hBridge5 : (rup q11EdgeS001G000082P01AtanRatio) = N3.frac (38524140161) 1099511627776 := root129_rup_cert (38524140161 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P01AtanUp = N3.frac (38524140161) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38524140161 : Int) * 1099511627776 = (38524140161 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P01AtanRatio) = q11EdgeS001G000082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P01AtanH0 : Rat := ((137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387 : Rat) / (63 * 2 ^ 330))
def q11EdgeS001G000082P01AtanH1 : Rat := ((622040156193594936262778874017059118438470030796406956191098382179523137995535101 : Rat) / (63 * 2 ^ 264))
def q11EdgeS001G000082P01AtanH2 : Rat := ((25287102269257266324338517801674471018926332924541435513743047 : Rat) / (315 * 2 ^ 198))
def q11EdgeS001G000082P01AtanH3 : Rat := ((48953920989333025960400420575777702024589 : Rat) / (63 * 2 ^ 132))
def q11EdgeS001G000082P01AtanH4 : Rat := ((73712863055893304989 : Rat) / (9 * 2 ^ 66))
def q11EdgeS001G000082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P01AtanP1 : Rat := ((90582847599324025 : Rat) / (1 * 2 ^ 66))
def q11EdgeS001G000082P01AtanP2 : Rat := ((8205252279202362279187636942200625 : Rat) / (1 * 2 ^ 132))
def q11EdgeS001G000082P01AtanP3 : Rat := ((743255116720993686486208552097815360117745932515625 : Rat) / (1 * 2 ^ 198))
def q11EdgeS001G000082P01AtanP4 : Rat := ((67326164965355560946016935069270554232480577122527150687017750390625 : Rat) / (1 * 2 ^ 264))
def q11EdgeS001G000082P01AtanP5 : Rat := ((6098595740503751252623107631088346259524872924552622359423963891443168019929697265625 : Rat) / (1 * 2 ^ 330))
def q11EdgeS001G000082P01AtanP6 : Rat := ((552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS001G000082P01AtanH6_exact : hsum (-q11EdgeS001G000082P01AtanDown ^ 2) 6 0 = q11EdgeS001G000082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge8 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (-90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P01AtanH5_exact : hsum (-q11EdgeS001G000082P01AtanDown ^ 2) 5 1 = q11EdgeS001G000082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge8 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (-90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-90582847599324025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH6)) = q11EdgeS001G000082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P01AtanDown ^ 2) 5 0 q11EdgeS001G000082P01AtanH6 q11EdgeS001G000082P01AtanH5 q11EdgeS001G000082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a5cd4f457729229c : q11EdgeS001G000082P01AtanH4 = N3.frac (73712863055893304989) (((9 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanH4_exact : hsum (-q11EdgeS001G000082P01AtanDown ^ 2) 4 2 = q11EdgeS001G000082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge8 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (-90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P01AtanH4 = N3.frac (73712863055893304989) (((9 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_a5cd4f457729229c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-90582847599324025 : Int) * (1 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (-8234804327211275 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH5) = N3.frac (-8234804327211275) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 66 : Nat) : Int) + (-8234804327211275 : Int) * 9) * (((9 * 2 ^ 66 : Nat) : Int) : Int) = (73712863055893304989 : Int) * 9 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH5)) = N3.frac (73712863055893304989) (((9 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (73712863055893304989 : Int) * ((9 * 2 ^ 66 : Nat) : Int) = (73712863055893304989 : Int) * ((9 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH5)) = q11EdgeS001G000082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P01AtanDown ^ 2) 4 1 q11EdgeS001G000082P01AtanH5 q11EdgeS001G000082P01AtanH4 q11EdgeS001G000082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35ab90b9c9333218 : q11EdgeS001G000082P01AtanH3 = N3.frac (48953920989333025960400420575777702024589) (((63 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanH3_exact : hsum (-q11EdgeS001G000082P01AtanDown ^ 2) 3 3 = q11EdgeS001G000082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge8 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (-90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P01AtanH3 = N3.frac (48953920989333025960400420575777702024589) (((63 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_35ab90b9c9333218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P01AtanH4 = N3.frac (73712863055893304989) (((9 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_a5cd4f457729229c
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-90582847599324025 : Int) * (73712863055893304989 : Int) * (((9 * 2 ^ 132 : Nat) : Int) : Int) = (-6677121040301825475074699199560060725 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((9 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH4) = N3.frac (-6677121040301825475074699199560060725) (((9 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 132 : Nat) : Int) + (-6677121040301825475074699199560060725 : Int) * 7) * (((63 * 2 ^ 132 : Nat) : Int) : Int) = (48953920989333025960400420575777702024589 : Int) * 7 * ((9 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH4)) = N3.frac (48953920989333025960400420575777702024589) (((63 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (48953920989333025960400420575777702024589 : Int) * ((63 * 2 ^ 132 : Nat) : Int) = (48953920989333025960400420575777702024589 : Int) * ((63 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH4)) = q11EdgeS001G000082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P01AtanDown ^ 2) 3 2 q11EdgeS001G000082P01AtanH4 q11EdgeS001G000082P01AtanH3 q11EdgeS001G000082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_489e7b3d6259acad : q11EdgeS001G000082P01AtanH2 = N3.frac (25287102269257266324338517801674471018926332924541435513743047) (((315 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanH2_exact : hsum (-q11EdgeS001G000082P01AtanDown ^ 2) 2 4 = q11EdgeS001G000082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge8 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (-90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P01AtanH2 = N3.frac (25287102269257266324338517801674471018926332924541435513743047) (((315 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_489e7b3d6259acad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P01AtanH3 = N3.frac (48953920989333025960400420575777702024589) (((63 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_35ab90b9c9333218
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-90582847599324025 : Int) * (48953920989333025960400420575777702024589 : Int) * (((63 * 2 ^ 198 : Nat) : Int) : Int) = (-4434385564366103089477030539767994159672845507510328450725 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((63 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH3) = N3.frac (-4434385564366103089477030539767994159672845507510328450725) (((63 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 198 : Nat) : Int) + (-4434385564366103089477030539767994159672845507510328450725 : Int) * 5) * (((315 * 2 ^ 198 : Nat) : Int) : Int) = (25287102269257266324338517801674471018926332924541435513743047 : Int) * 5 * ((63 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH3)) = N3.frac (25287102269257266324338517801674471018926332924541435513743047) (((315 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (25287102269257266324338517801674471018926332924541435513743047 : Int) * ((315 * 2 ^ 198 : Nat) : Int) = (25287102269257266324338517801674471018926332924541435513743047 : Int) * ((315 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH3)) = q11EdgeS001G000082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P01AtanDown ^ 2) 2 3 q11EdgeS001G000082P01AtanH3 q11EdgeS001G000082P01AtanH2 q11EdgeS001G000082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14364f1ec78f2d34 : q11EdgeS001G000082P01AtanH1 = N3.frac (622040156193594936262778874017059118438470030796406956191098382179523137995535101) (((63 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanH1_exact : hsum (-q11EdgeS001G000082P01AtanDown ^ 2) 1 5 = q11EdgeS001G000082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge8 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (-90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P01AtanH1 = N3.frac (622040156193594936262778874017059118438470030796406956191098382179523137995535101) (((63 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_14364f1ec78f2d34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P01AtanH2 = N3.frac (25287102269257266324338517801674471018926332924541435513743047) (((315 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_489e7b3d6259acad
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-90582847599324025 : Int) * (25287102269257266324338517801674471018926332924541435513743047 : Int) * (((63 * 2 ^ 264 : Nat) : Int) : Int) = (-458115546216930334338741389647074180709406766076716085025589447017846948760835 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((315 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH2) = N3.frac (-458115546216930334338741389647074180709406766076716085025589447017846948760835) (((63 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 264 : Nat) : Int) + (-458115546216930334338741389647074180709406766076716085025589447017846948760835 : Int) * 3) * (((63 * 2 ^ 264 : Nat) : Int) : Int) = (622040156193594936262778874017059118438470030796406956191098382179523137995535101 : Int) * 3 * ((63 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH2)) = N3.frac (622040156193594936262778874017059118438470030796406956191098382179523137995535101) (((63 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (622040156193594936262778874017059118438470030796406956191098382179523137995535101 : Int) * ((63 * 2 ^ 264 : Nat) : Int) = (622040156193594936262778874017059118438470030796406956191098382179523137995535101 : Int) * ((63 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH2)) = q11EdgeS001G000082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P01AtanDown ^ 2) 1 4 q11EdgeS001G000082P01AtanH2 q11EdgeS001G000082P01AtanH1 q11EdgeS001G000082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ddeecb0b6837e3f7 : q11EdgeS001G000082P01AtanH0 = N3.frac (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387) (((63 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanH0_exact : hsum (-q11EdgeS001G000082P01AtanDown ^ 2) 0 6 = q11EdgeS001G000082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge8 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (-90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P01AtanH0 = N3.frac (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387) (((63 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_ddeecb0b6837e3f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P01AtanH1 = N3.frac (622040156193594936262778874017059118438470030796406956191098382179523137995535101) (((63 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_14364f1ec78f2d34
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-90582847599324025 : Int) * (622040156193594936262778874017059118438470030796406956191098382179523137995535101 : Int) * (((63 * 2 ^ 330 : Nat) : Int) : Int) = (-56346168669144122613040046960546633976338599239211793161170540037363022520829522381127075760101525 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((63 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH1) = N3.frac (-56346168669144122613040046960546633976338599239211793161170540037363022520829522381127075760101525) (((63 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 330 : Nat) : Int) + (-56346168669144122613040046960546633976338599239211793161170540037363022520829522381127075760101525 : Int) * 1) * (((63 * 2 ^ 330 : Nat) : Int) : Int) = (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387 : Int) * 1 * ((63 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH1)) = N3.frac (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387) (((63 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387 : Int) * ((63 * 2 ^ 330 : Nat) : Int) = (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387 : Int) * ((63 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P01AtanDown ^ 2)) * q11EdgeS001G000082P01AtanH1)) = q11EdgeS001G000082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P01AtanDown ^ 2) 0 5 q11EdgeS001G000082P01AtanH1 q11EdgeS001G000082P01AtanH0 q11EdgeS001G000082P01AtanH1_exact hBridge33
theorem q11EdgeS001G000082P01AtanP0_exact : (q11EdgeS001G000082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_135d3fd166ffdd79 : q11EdgeS001G000082P01AtanP1 = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanP1_exact : (q11EdgeS001G000082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P01AtanP1 = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_135d3fd166ffdd79
  have hBridge2 : q11EdgeS001G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge10 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (90582847599324025 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01AtanP0 * (q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90582847599324025 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (90582847599324025 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P01AtanP0 * (q11EdgeS001G000082P01AtanDown ^ 2)) = q11EdgeS001G000082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01AtanDown ^ 2) 0 q11EdgeS001G000082P01AtanP0 q11EdgeS001G000082P01AtanP1 q11EdgeS001G000082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_063da49d14e1f53d : q11EdgeS001G000082P01AtanP2 = N3.frac (8205252279202362279187636942200625) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanP2_exact : (q11EdgeS001G000082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P01AtanP2 = N3.frac (8205252279202362279187636942200625) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_063da49d14e1f53d
  have hBridge2 : q11EdgeS001G000082P01AtanP1 = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_135d3fd166ffdd79
  have hBridge3 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge10 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90582847599324025 : Int) * (90582847599324025 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (8205252279202362279187636942200625 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01AtanP1 * (q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (8205252279202362279187636942200625) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8205252279202362279187636942200625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (8205252279202362279187636942200625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P01AtanP1 * (q11EdgeS001G000082P01AtanDown ^ 2)) = q11EdgeS001G000082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01AtanDown ^ 2) 1 q11EdgeS001G000082P01AtanP1 q11EdgeS001G000082P01AtanP2 q11EdgeS001G000082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ffa7a6741f88407 : q11EdgeS001G000082P01AtanP3 = N3.frac (743255116720993686486208552097815360117745932515625) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanP3_exact : (q11EdgeS001G000082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P01AtanP3 = N3.frac (743255116720993686486208552097815360117745932515625) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_2ffa7a6741f88407
  have hBridge2 : q11EdgeS001G000082P01AtanP2 = N3.frac (8205252279202362279187636942200625) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_063da49d14e1f53d
  have hBridge3 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge10 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8205252279202362279187636942200625 : Int) * (90582847599324025 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (743255116720993686486208552097815360117745932515625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01AtanP2 * (q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (743255116720993686486208552097815360117745932515625) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (743255116720993686486208552097815360117745932515625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (743255116720993686486208552097815360117745932515625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P01AtanP2 * (q11EdgeS001G000082P01AtanDown ^ 2)) = q11EdgeS001G000082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01AtanDown ^ 2) 2 q11EdgeS001G000082P01AtanP2 q11EdgeS001G000082P01AtanP3 q11EdgeS001G000082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b10060d15210dee9 : q11EdgeS001G000082P01AtanP4 = N3.frac (67326164965355560946016935069270554232480577122527150687017750390625) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanP4_exact : (q11EdgeS001G000082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P01AtanP4 = N3.frac (67326164965355560946016935069270554232480577122527150687017750390625) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_b10060d15210dee9
  have hBridge2 : q11EdgeS001G000082P01AtanP3 = N3.frac (743255116720993686486208552097815360117745932515625) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_2ffa7a6741f88407
  have hBridge3 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge10 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (743255116720993686486208552097815360117745932515625 : Int) * (90582847599324025 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (67326164965355560946016935069270554232480577122527150687017750390625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01AtanP3 * (q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (67326164965355560946016935069270554232480577122527150687017750390625) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67326164965355560946016935069270554232480577122527150687017750390625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (67326164965355560946016935069270554232480577122527150687017750390625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P01AtanP3 * (q11EdgeS001G000082P01AtanDown ^ 2)) = q11EdgeS001G000082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01AtanDown ^ 2) 3 q11EdgeS001G000082P01AtanP3 q11EdgeS001G000082P01AtanP4 q11EdgeS001G000082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e80b26948dd304c : q11EdgeS001G000082P01AtanP5 = N3.frac (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanP5_exact : (q11EdgeS001G000082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P01AtanP5 = N3.frac (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_4e80b26948dd304c
  have hBridge2 : q11EdgeS001G000082P01AtanP4 = N3.frac (67326164965355560946016935069270554232480577122527150687017750390625) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_b10060d15210dee9
  have hBridge3 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge10 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67326164965355560946016935069270554232480577122527150687017750390625 : Int) * (90582847599324025 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01AtanP4 * (q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P01AtanP4 * (q11EdgeS001G000082P01AtanDown ^ 2)) = q11EdgeS001G000082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01AtanDown ^ 2) 4 q11EdgeS001G000082P01AtanP4 q11EdgeS001G000082P01AtanP5 q11EdgeS001G000082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ee9b378f0ff4214 : q11EdgeS001G000082P01AtanP6 = N3.frac (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanP6_exact : (q11EdgeS001G000082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P01AtanP6 = N3.frac (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_5ee9b378f0ff4214
  have hBridge2 : q11EdgeS001G000082P01AtanP5 = N3.frac (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_4e80b26948dd304c
  have hBridge3 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (300969845 : Int) * (300969845 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (90582847599324025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P01AtanDown ^ 2) = (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanDown) := pow_two q11EdgeS001G000082P01AtanDown
  have hBridge10 : (q11EdgeS001G000082P01AtanDown ^ 2) = N3.frac (90582847599324025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6098595740503751252623107631088346259524872924552622359423963891443168019929697265625 : Int) * (90582847599324025 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P01AtanP5 * (q11EdgeS001G000082P01AtanDown ^ 2)) = N3.frac (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P01AtanP5 * (q11EdgeS001G000082P01AtanDown ^ 2)) = q11EdgeS001G000082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P01AtanDown ^ 2) 5 q11EdgeS001G000082P01AtanP5 q11EdgeS001G000082P01AtanP6 q11EdgeS001G000082P01AtanP5_exact hBridge19
def q11EdgeS001G000082P01AtanSeries : QI := ⟨((39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Rat) / (819 * 2 ^ 429)), ((39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Rat) / (819 * 2 ^ 429))⟩
def q11EdgeS001G000082P01AtanShifted : QI := ⟨((39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Rat) / (819 * 2 ^ 429)), ((39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Rat) / (819 * 2 ^ 429))⟩
def q11EdgeS001G000082P01AtanPositive : QI := ⟨((166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869 : Rat) / (78105926513671875 * 2 ^ 429)), ((166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283 : Rat) / (78105926513671875 * 2 ^ 429))⟩
def q11EdgeS001G000082P01AtanValue : QI := ⟨((844300219417 : Rat) / 549755813888), ((422150109709 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0da6c4573c045e0c : q11EdgeS001G000082P01AtanSeries.lo = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80683f70bd5c39a8 : q11EdgeS001G000082P01AtanSeries.hi = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanSeries_exact : atser q11EdgeS001G000082P01AtanRatio = q11EdgeS001G000082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P01AtanRatio q11EdgeS001G000082P01AtanDown q11EdgeS001G000082P01AtanUp q11EdgeS001G000082P01AtanH0 q11EdgeS001G000082P01AtanP6 q11EdgeS001G000082P01AtanSeries
    q11EdgeS001G000082P01AtanDown_exact q11EdgeS001G000082P01AtanUp_exact q11EdgeS001G000082P01AtanH0_exact q11EdgeS001G000082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P01AtanDown = N3.frac (300969845) (8589934592) := rfl
  have hBridge5 : q11EdgeS001G000082P01AtanUp = N3.frac (38524140161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P01AtanH0 = N3.frac (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387) (((63 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_ddeecb0b6837e3f7
  have hBridge7 : q11EdgeS001G000082P01AtanP6 = N3.frac (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_5ee9b378f0ff4214
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (300969845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300969845 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (300969845 : Int) * (137740449492660607112854600261449599383273335547033171701662377663789675927039853640700203076692289387 : Int) * (((63 * 2 ^ 363 : Nat) : Int) : Int) = (41455721734036391560361746548225445401695871392223563896907712047802240876361416059064225811460601449500535015 : Int) * 8589934592 * ((63 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanH0) = N3.frac (41455721734036391560361746548225445401695871392223563896907712047802240876361416059064225811460601449500535015) (((63 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (300969845 : Int) * (552428168531937948688981035532280786181646667671334163388878886067087818818967234623974116640869140625 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (166264220256691241966540575472090040713568339413807954098355553063384080431332651664856123169414305919189453125 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanP6) = N3.frac (166264220256691241966540575472090040713568339413807954098355553063384080431332651664856123169414305919189453125) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (166264220256691241966540575472090040713568339413807954098355553063384080431332651664856123169414305919189453125 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (166264220256691241966540575472090040713568339413807954098355553063384080431332651664856123169414305919189453125 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanP6) / (13 : Rat)) = N3.frac (166264220256691241966540575472090040713568339413807954098355553063384080431332651664856123169414305919189453125) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((41455721734036391560361746548225445401695871392223563896907712047802240876361416059064225811460601449500535015 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (166264220256691241966540575472090040713568339413807954098355553063384080431332651664856123169414305919189453125 : Int) * ((63 * 2 ^ 363 : Nat) : Int)) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * ((63 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanH0) - ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanP6) / (13 : Rat))) = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((41455721734036391560361746548225445401695871392223563896907712047802240876361416059064225811460601449500535015 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (166264220256691241966540575472090040713568339413807954098355553063384080431332651664856123169414305919189453125 : Int) * ((63 * 2 ^ 363 : Nat) : Int)) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (39765600639371779272499235789032756130740554991190167300195980414859974918719389234288220334863852637848734936882574954512342927355 : Int) * ((63 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanH0) + ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanP6) / (13 : Rat))) = N3.frac (39765600639371779272499235789032756130740554991190167300195980414859974918719389234288220334863852637848734936882574954512342927355) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38524140161 : Int) * 8589934592 - (300969845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS001G000082P01AtanUp - q11EdgeS001G000082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((39765600639371779272499235789032756130740554991190167300195980414859974918719389234288220334863852637848734936882574954512342927355 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * ((819 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanH0) + ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P01AtanUp - q11EdgeS001G000082P01AtanDown)) = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P01AtanSeries.lo = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0da6c4573c045e0c
  have hBridge52 : q11EdgeS001G000082P01AtanSeries.hi = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_80683f70bd5c39a8
  have hInt53 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * ((819 * 2 ^ 429 : Nat) : Int) = (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanH0) - ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanP6) / (13 : Rat))) = q11EdgeS001G000082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * ((819 * 2 ^ 429 : Nat) : Int) = (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanH0) + ((q11EdgeS001G000082P01AtanDown * q11EdgeS001G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P01AtanUp - q11EdgeS001G000082P01AtanDown)) = q11EdgeS001G000082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_672e67436c6b6b29 : q11EdgeS001G000082P01AtanShifted.lo = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_493034cfed96e29d : q11EdgeS001G000082P01AtanShifted.hi = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanShifted_exact : atanS q11EdgeS001G000082P01AtanReduced = q11EdgeS001G000082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P01AtanReduced q11EdgeS001G000082P01AtanRatio q11EdgeS001G000082P01AtanIndex q11EdgeS001G000082P01AtanSeries q11EdgeS001G000082P01AtanShifted
    q11EdgeS001G000082P01AtanIndex_exact q11EdgeS001G000082P01AtanRatio_exact q11EdgeS001G000082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P01AtanSeries.lo = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0da6c4573c045e0c
  have hBridge5 : q11EdgeS001G000082P01AtanSeries.hi = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_80683f70bd5c39a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 429 : Nat) : Int) + (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * 1) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * 1 * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P01AtanSeries.lo) = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 429 : Nat) : Int) + (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * 1) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * 1 * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P01AtanSeries.hi) = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P01AtanShifted.lo = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_672e67436c6b6b29
  have hBridge17 : q11EdgeS001G000082P01AtanShifted.hi = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_493034cfed96e29d
  have hInt18 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * ((819 * 2 ^ 429 : Nat) : Int) = (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P01AtanSeries.lo) = q11EdgeS001G000082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * ((819 * 2 ^ 429 : Nat) : Int) = (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P01AtanSeries.hi) = q11EdgeS001G000082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_468973982b60e830 : q11EdgeS001G000082P01AtanPositive.lo = N3.frac (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_deb80565f114a7ff : q11EdgeS001G000082P01AtanPositive.hi = N3.frac (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P01AtanPositive_exact : atanP q11EdgeS001G000082P01AtanMagnitude = q11EdgeS001G000082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P01AtanMagnitude q11EdgeS001G000082P01AtanReduced q11EdgeS001G000082P01AtanShifted q11EdgeS001G000082P01AtanPositive
    q11EdgeS001G000082P01AtanReduced_exact q11EdgeS001G000082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P01AtanMagnitude = N3.frac (1269308062178913064783) (44473382962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt7 : (1 : Int) * 44473382962500000000 < (1269308062178913064783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224834679216413064782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082P01AtanShifted.lo = N3.frac (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_672e67436c6b6b29
  have hBridge24 : q11EdgeS001G000082P01AtanShifted.hi = N3.frac (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_493034cfed96e29d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 429 : Nat) : Int) - (39765600640404427050894342300228165213685118821793697106996338841133563792257861110475619230567797727856758805996835060882303961083 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) = (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869 : Int) * 100000000000000000000 * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P01AtanShifted.hi) = N3.frac (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 429 : Nat) : Int) - (39765600639371779251549944036689659642956442481706822170286369648720172702326589548301826200515938528076863417536372408694471833605 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) = (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283 : Int) * 200000000000000000000 * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P01AtanShifted.lo) = N3.frac (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P01AtanPositive.lo = N3.frac (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_468973982b60e830
  have hBridge46 : q11EdgeS001G000082P01AtanPositive.hi = N3.frac (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_deb80565f114a7ff
  have hInt47 : (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869 : Int) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) = (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869 : Int) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P01AtanShifted.hi) = q11EdgeS001G000082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283 : Int) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) = (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283 : Int) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P01AtanShifted.lo) = q11EdgeS001G000082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P01AtanValue_exact : atanI q11EdgeS001G000082P01AtanArgument = q11EdgeS001G000082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P01AtanArgument q11EdgeS001G000082P01AtanMagnitude q11EdgeS001G000082P01AtanPositive q11EdgeS001G000082P01AtanValue
    q11EdgeS001G000082P01AtanMagnitude_exact q11EdgeS001G000082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P01AtanArgument = N3.frac (1269308062178913064783) (44473382962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44473382962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44473382962499999999 rfl
  have hInt7 : (0 : Int) * 44473382962500000000 ≤ (1269308062178913064783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269308062178913064783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P01AtanPositive.lo = N3.frac (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_468973982b60e830
  have hBridge10 : q11EdgeS001G000082P01AtanPositive.hi = N3.frac (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283) (((78105926513671875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_deb80565f114a7ff
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1688600438834 : Int) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) ≤ (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83944346126140596528025407247464377419573617448988965124187380406367319580804183737814859391332936164810722852758053891151001193104785967461433344 rfl
  have hInt13 : (166295003105138072463209026253091278216944984853565891000143234938060134003951534547333651727194475179440281249243305745659953557235972908886746869 : Int) * 1099511627776 < ((1688600438834 : Int)+1) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24336621561702123980298320208303518904319069620560298594638092259580349023703614708351133278692427493224717676940772199086131606895214032538566655 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P01AtanPositive.lo) = N3.frac (1688600438834) 1099511627776 := root129_rdn_cert (1688600438834 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1688600438836 : Int)-1) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) < (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83944348918113966576618924884831931954250141378631241398681796662537425063034682284487597152298401726379451115374559086683000920669624701296836607 rfl
  have hInt17 : (166295003105236553432163249834620025202925541282677356341663169983707314134680525913098482331536351940204807901098649415393214725899138365021526283 : Int) * 1099511627776 ≤ (1688600438836 : Int) * ((78105926513671875 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24336618769728753931704802570935964369642545690918022320143676003410243541473116161678395517726961931655989414324267003554131879330375298703163392 rfl
  have hBridge18 : (rup q11EdgeS001G000082P01AtanPositive.hi) = N3.frac (1688600438836) 1099511627776 := root129_rup_cert (1688600438836 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P01AtanValue.lo = N3.frac (844300219417) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G000082P01AtanValue.hi = N3.frac (422150109709) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688600438834 : Int) * 549755813888 = (844300219417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P01AtanPositive.lo) = q11EdgeS001G000082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688600438836 : Int) * 274877906944 = (422150109709 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P01AtanPositive.hi) = q11EdgeS001G000082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P01 : EV := ⟨⟨((-531087264619 : Rat) / 1099511627776), ((-66385908077 : Rat) / 137438953472)⟩, ⟨((389295238135 : Rat) / 549755813888), ((778590476271 : Rat) / 1099511627776)⟩, ⟨((844300219417 : Rat) / 549755813888), ((422150109709 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G000082P01AtU_exact : edge q11EdgeS001G000082P01U q11EdgeS001G000082Y = q11EdgeS001G000082P01 := by
  refine q11Edge082_exact q11EdgeS001G000082P01U q11EdgeS001G000082Y q11EdgeS001G000082P01LogArgument q11EdgeS001G000082P01AtanArgument q11EdgeS001G000082P01LogValue q11EdgeS001G000082P01AtanValue q11EdgeS001G000082P01
    q11EdgeS001G000082P01LogArgument_exact q11EdgeS001G000082P01AtanArgument_exact q11EdgeS001G000082P01LogValue_exact q11EdgeS001G000082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P01U = N3.frac (1269308062178913064783) (625603461197804522500) := rfl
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
  have hInt18 : (0 : Int) * 625603461197804522500 ≤ (1269308062178913064783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269308062178913064783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P01LogValue.lo = N3.frac (389295238135) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G000082P01LogValue.hi = N3.frac (778590476271) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389295238135 : Int) * (549755813888 : Int) = (389295238135 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.lo) = N3.frac (389295238135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778590476271 : Int) * (1099511627776 : Int) = (778590476271 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.hi) = N3.frac (778590476271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P01AtanValue.lo = N3.frac (844300219417) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G000082P01AtanValue.hi = N3.frac (422150109709) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389295238135 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160460575753 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160460575753) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269308062178913064783 : Int) * (-160460575753 : Int) * (343929139981948852625714708480000 : Int) = (-203673902465153114070813968006599 : Int) * 625603461197804522500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.lo) - (1 : Rat))) = N3.frac (-203673902465153114070813968006599) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (844300219417 : Int) * (2149557124887180328910716928 : Int) = (234680543709093871767890625 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.lo) = N3.frac (234680543709093871767890625) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203673902465153114070813968006599 : Int) * 2149557124887180328910716928 + (234680543709093871767890625 : Int) * 343929139981948852625714708480000) * (343929139981948852625714708480000 : Int) = (-166125015471698094587951468006599 : Int) * 343929139981948852625714708480000 * 2149557124887180328910716928 := rfl
  have hBridge57 : ((q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.lo)) = N3.frac (-166125015471698094587951468006599) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778590476271 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320921151505 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320921151505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625603461197804522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137571655992779541050285883392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269308062178913064783 : Int) * (-320921151505 : Int) * (137571655992779541050285883392000 : Int) = (-81469560985807384015889804589683 : Int) * 625603461197804522500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.hi) - (1 : Rat))) = N3.frac (-81469560985807384015889804589683) (137571655992779541050285883392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (422150109709 : Int) * (1074778562443590164455358464 : Int) = (117340271854685915205703125 : Int) * 250241384479121809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.hi) = N3.frac (117340271854685915205703125) (1074778562443590164455358464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137571655992779541050285883392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137571655992779541050285883392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81469560985807384015889804589683 : Int) * 1074778562443590164455358464 + (117340271854685915205703125 : Int) * 137571655992779541050285883392000) * (137571655992779541050285883392000 : Int) = (-66450006188407586869559804589683 : Int) * 137571655992779541050285883392000 * 1074778562443590164455358464 := rfl
  have hBridge77 : ((q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.hi)) = N3.frac (-66450006188407586869559804589683) (137571655992779541050285883392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343929139981948852625714708480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-531087264619 : Int) * 343929139981948852625714708480000 ≤ (-166125015471698094587951468006599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178406738520245761293750869426176 rfl
  have hInt80 : (-166125015471698094587951468006599 : Int) * 1099511627776 < ((-531087264619 : Int)+1) * 343929139981948852625714708480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165522401461703091331963839053823 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.lo))) = N3.frac (-531087264619) 1099511627776 := root129_rdn_cert (-531087264619 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137571655992779541050285883392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-531087264616 : Int)-1) * 137571655992779541050285883392000 < (-66450006188407586869559804589683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94902778819168127523878435028991 rfl
  have hInt84 : (-66450006188407586869559804589683 : Int) * 1099511627776 ≤ (-531087264616 : Int) * 137571655992779541050285883392000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42668877173611413526407448363008 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.hi))) = N3.frac (-531087264616) 1099511627776 := root129_rup_cert (-531087264616 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P01.g.lo = N3.frac (-531087264619) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-531087264619 : Int) * 1099511627776 = (-531087264619 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.lo))) = q11EdgeS001G000082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P01.g.hi = N3.frac (-66385908077) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-531087264616 : Int) * 137438953472 = (-66385908077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P01AtanValue.hi))) = q11EdgeS001G000082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P01.l.lo = N3.frac (389295238135) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389295238135 : Int) * 549755813888 = (389295238135 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.lo) = q11EdgeS001G000082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P01.l.hi = N3.frac (778590476271) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778590476271 : Int) * 1099511627776 = (778590476271 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P01LogValue.hi) = q11EdgeS001G000082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P01.a.lo = N3.frac (844300219417) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844300219417 : Int) * 549755813888 = (844300219417 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G000082P01AtanValue.lo = q11EdgeS001G000082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P01.a.hi = N3.frac (422150109709) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422150109709 : Int) * 274877906944 = (422150109709 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G000082P01AtanValue.hi = q11EdgeS001G000082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P01_exact : edge (q11EdgeS001G000082X - pinnedEdge 1) q11EdgeS001G000082Y = q11EdgeS001G000082P01 := by
  rw [q11EdgeS001G000082P01U_exact]
  exact q11EdgeS001G000082P01AtU_exact

end Li2Lean.P0.Q11Data
end
