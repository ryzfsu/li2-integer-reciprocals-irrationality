/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082P05U : Rat := ((152839659565882765093 : Rat) / 100292957895159222500)
def q11EdgeS001G030082P05LogArgument : Rat := ((23513591586015386893030750403299419298649 : Rat) / 10058677403360180622001898626804506250000)
def q11EdgeS001G030082P05AtanArgument : Rat := ((8044192608730671847 : Rat) / 652355735000000000)
theorem q11EdgeS001G030082P05U_exact : q11EdgeS001G030082X - pinnedEdge 5 = q11EdgeS001G030082P05U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (28 : Int) * 200585915790318445000) * (100292957895159222500 : Int) = (152839659565882765093 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 5) = N3.frac (152839659565882765093) (100292957895159222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P05U = N3.frac (152839659565882765093) (100292957895159222500) := rfl
  have hInt9 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (152839659565882765093 : Int) * 100292957895159222500 = (152839659565882765093 : Int) * 100292957895159222500 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 5) = q11EdgeS001G030082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P05LogArgument_exact : q11EdgeS001G030082P05U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P05LogArgument := by
  have hBridge1 : q11EdgeS001G030082P05U = N3.frac (152839659565882765093) (100292957895159222500) := rfl
  have hInt2 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152839659565882765093 : Int) * (152839659565882765093 : Int) * (10058677403360180622001898626804506250000 : Int) = (23359961536214939021805750403299419298649 : Int) * 100292957895159222500 * 100292957895159222500 := rfl
  have hBridge6 : (q11EdgeS001G030082P05U * q11EdgeS001G030082P05U) = N3.frac (23359961536214939021805750403299419298649) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05U ^ 2) = (q11EdgeS001G030082P05U * q11EdgeS001G030082P05U) := pow_two q11EdgeS001G030082P05U
  have hBridge8 : (q11EdgeS001G030082P05U ^ 2) = N3.frac (23359961536214939021805750403299419298649) (10058677403360180622001898626804506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23359961536214939021805750403299419298649 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 10058677403360180622001898626804506250000) * (10058677403360180622001898626804506250000 : Int) = (23513591586015386893030750403299419298649 : Int) * 10058677403360180622001898626804506250000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P05U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (23513591586015386893030750403299419298649) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P05LogArgument = N3.frac (23513591586015386893030750403299419298649) (10058677403360180622001898626804506250000) := rfl
  have hInt23 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23513591586015386893030750403299419298649 : Int) * 10058677403360180622001898626804506250000 = (23513591586015386893030750403299419298649 : Int) * 10058677403360180622001898626804506250000 := rfl
  have hBridge26 : ((q11EdgeS001G030082P05U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P05AtanArgument_exact : q11EdgeS001G030082P05U / q11EdgeS001G030082Y = q11EdgeS001G030082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P05U = N3.frac (152839659565882765093) (100292957895159222500) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (652355735000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152839659565882765093 : Int) * 40117183158063689 * (652355735000000000 : Int) = (8044192608730671847 : Int) * 100292957895159222500 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P05U / q11EdgeS001G030082Y) = N3.frac (8044192608730671847) (652355735000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P05AtanArgument = N3.frac (8044192608730671847) (652355735000000000) := rfl
  have hInt10 : (652355735000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (652355735000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8044192608730671847 : Int) * 652355735000000000 = (8044192608730671847 : Int) * 652355735000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P05U / q11EdgeS001G030082Y) = q11EdgeS001G030082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P05LogK : Int := 1
def q11EdgeS001G030082P05LogDown : Rat := ((642566271957 : Rat) / 549755813888)
def q11EdgeS001G030082P05LogUp : Rat := ((1285132543915 : Rat) / 1099511627776)
def q11EdgeS001G030082P05LogY : Rat := ((92810458069 : Rat) / 1192322085845)
theorem q11EdgeS001G030082P05LogK_exact : logRed q11EdgeS001G030082P05LogArgument = q11EdgeS001G030082P05LogK := by
  have hBridge1 : q11EdgeS001G030082P05LogArgument = N3.frac (23513591586015386893030750403299419298649) (10058677403360180622001898626804506250000) := rfl
  have hInt2 : (10058677403360180622001898626804506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2259583766764869732291339792476431996151 : Int) * 23513591586015386893030750403299419298649 + (5282098999253181004743107771320615687118 : Int) * 10058677403360180622001898626804506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P05LogArgument.num = (23513591586015386893030750403299419298649 : Int) ∧ q11EdgeS001G030082P05LogArgument.den = (10058677403360180622001898626804506250000 : Nat) := N3.canonical hInt2 (-2259583766764869732291339792476431996151) (5282098999253181004743107771320615687118) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23513591586015386893030750403299419298649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23513591586015386893030750403299419298649 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23513591586015386893030750403299419298649 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10058677403360180622001898626804506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10058677403360180622001898626804506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10058677403360180622001898626804506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23513591586015386893030750403299419298649 : Int) * 1 * (40234709613440722488007594507218025000000 : Int) = (23513591586015386893030750403299419298649 : Int) * 10058677403360180622001898626804506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P05LogArgument / pow2z (2 : Int)) = N3.frac (23513591586015386893030750403299419298649) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23513591586015386893030750403299419298649 : Int) * 3 ≤ (4 : Int) * 40234709613440722488007594507218025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90398063695716729272938126818973842104053 rfl
  have hBridge42 : (q11EdgeS001G030082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23513591586015386893030750403299419298649 : Int) * 3 < (2 : Int) * 40234709613440722488007594507218025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9928644468835284296922937804537792104052 rfl
  have hBridge46 : (q11EdgeS001G030082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23513591586015386893030750403299419298649 : Int) - (Nat.log2 10058677403360180622001898626804506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G030082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS001G030082P05LogDown_exact : rdn (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK) = q11EdgeS001G030082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogArgument = N3.frac (23513591586015386893030750403299419298649) (10058677403360180622001898626804506250000) := rfl
  have hInt10 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20117354806720361244003797253609012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23513591586015386893030750403299419298649 : Int) * 1 * (20117354806720361244003797253609012500000 : Int) = (23513591586015386893030750403299419298649 : Int) * 10058677403360180622001898626804506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK) = N3.frac (23513591586015386893030750403299419298649) (20117354806720361244003797253609012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20117354806720361244003797253609012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285132543914 : Int) * 20117354806720361244003797253609012500000 ≤ (23513591586015386893030750403299419298649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18761931811001922748076142530685342674624 rfl
  have hInt18 : (23513591586015386893030750403299419298649 : Int) * 1099511627776 < ((1285132543914 : Int)+1) * 20117354806720361244003797253609012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355422995718438495927654722923669825375 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK)) = N3.frac (1285132543914) 1099511627776 := root129_rdn_cert (1285132543914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P05LogDown = N3.frac (642566271957) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285132543914 : Int) * 549755813888 = (642566271957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK)) = q11EdgeS001G030082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P05LogUp_exact : rup (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK) = q11EdgeS001G030082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogArgument = N3.frac (23513591586015386893030750403299419298649) (10058677403360180622001898626804506250000) := rfl
  have hInt10 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20117354806720361244003797253609012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23513591586015386893030750403299419298649 : Int) * 1 * (20117354806720361244003797253609012500000 : Int) = (23513591586015386893030750403299419298649 : Int) * 10058677403360180622001898626804506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK) = N3.frac (23513591586015386893030750403299419298649) (20117354806720361244003797253609012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20117354806720361244003797253609012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285132543915 : Int)-1) * 20117354806720361244003797253609012500000 < (23513591586015386893030750403299419298649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18761931811001922748076142530685342674623 rfl
  have hInt18 : (23513591586015386893030750403299419298649 : Int) * 1099511627776 ≤ (1285132543915 : Int) * 20117354806720361244003797253609012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1355422995718438495927654722923669825376 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK)) = N3.frac (1285132543915) 1099511627776 := root129_rup_cert (1285132543915 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P05LogUp = N3.frac (1285132543915) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285132543915 : Int) * 1099511627776 = (1285132543915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P05LogArgument / pow2z q11EdgeS001G030082P05LogK)) = q11EdgeS001G030082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P05LogY_exact : logCoordinate q11EdgeS001G030082P05LogDown = q11EdgeS001G030082P05LogY := by
  have hBridge1 : q11EdgeS001G030082P05LogDown = N3.frac (642566271957) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((642566271957 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (92810458069 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P05LogDown - (1 : Rat)) = N3.frac (92810458069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((642566271957 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1192322085845 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P05LogDown + (1 : Rat)) = N3.frac (1192322085845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92810458069 : Int) * 549755813888 * (1192322085845 : Int) = (92810458069 : Int) * 549755813888 * (1192322085845 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P05LogDown - (1 : Rat)) / (q11EdgeS001G030082P05LogDown + (1 : Rat))) = N3.frac (92810458069) (1192322085845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P05LogDown = ((q11EdgeS001G030082P05LogDown - (1 : Rat)) / (q11EdgeS001G030082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P05LogDown = N3.frac (92810458069) (1192322085845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt23 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92810458069 : Int) * 1192322085845 = (92810458069 : Int) * 1192322085845 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P05LogDown = q11EdgeS001G030082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P05LogH0 : Rat := ((576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484 : Rat) / 574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875)
def q11EdgeS001G030082P05LogH1 : Rat := ((135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169 : Rat) / 404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875)
def q11EdgeS001G030082P05LogH2 : Rat := ((57136169182879430770497286168984078651602640260732842793554589676220585504 : Rat) / 284443966673804678413457182304679559046769443275449824564883131089494046875)
def q11EdgeS001G030082P05LogH3 : Rat := ((201030292191445328792681100986431428227622653807423 : Rat) / 1400578931671907783819641602591460930725701191033125)
def q11EdgeS001G030082P05LogH4 : Rat := ((15715475550474285507883124 : Rat) / 140741563682983383387038475)
def q11EdgeS001G030082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P05LogP1 : Rat := ((8613781126977607208761 : Rat) / 1421631956393771549364025)
def q11EdgeS001G030082P05LogP2 : Rat := ((74197225303475616923889803144393473435155121 : Rat) / 2021037419439982372034114866654344777381964200625)
def q11EdgeS001G030082P05LogP3 : Rat := ((639118658993183633586950003842018357624061830763293846171865215081 : Rat) / 2873171380543481600135931134390702616634034780560099238029122536257515625)
def q11EdgeS001G030082P05LogP4 : Rat := ((5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641 : Rat) / 4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625)
def q11EdgeS001G030082P05LogP5 : Rat := ((47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801 : Rat) / 5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625)
def q11EdgeS001G030082P05LogP6 : Rat := ((408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561 : Rat) / 8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625)
theorem q11EdgeS001G030082P05LogH6_exact : hsum (q11EdgeS001G030082P05LogY ^ 2) 6 0 = q11EdgeS001G030082P05LogH6 := by
  have hBridge1 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt2 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge6 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge8 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P05LogH5_exact : hsum (q11EdgeS001G030082P05LogY ^ 2) 5 1 = q11EdgeS001G030082P05LogH5 := by
  have hBridge1 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt2 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge6 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge8 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8613781126977607208761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1421631956393771549364025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH6)) = q11EdgeS001G030082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 5 0 q11EdgeS001G030082P05LogH6 q11EdgeS001G030082P05LogH5 q11EdgeS001G030082P05LogH6_exact hBridge32
theorem q11EdgeS001G030082P05LogH4_exact : hsum (q11EdgeS001G030082P05LogY ^ 2) 4 2 = q11EdgeS001G030082P05LogH4 := by
  have hBridge1 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt2 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge6 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge8 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogH4 = N3.frac (15715475550474285507883124) (140741563682983383387038475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15637951520331487043004275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8613781126977607208761 : Int) * (1 : Int) * (15637951520331487043004275 : Int) = (8613781126977607208761 : Int) * 1421631956393771549364025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH5) = N3.frac (8613781126977607208761) (15637951520331487043004275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15637951520331487043004275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140741563682983383387038475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15637951520331487043004275 + (8613781126977607208761 : Int) * 9) * (140741563682983383387038475 : Int) = (15715475550474285507883124 : Int) * 9 * 15637951520331487043004275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH5)) = N3.frac (15715475550474285507883124) (140741563682983383387038475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140741563682983383387038475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140741563682983383387038475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15715475550474285507883124 : Int) * 140741563682983383387038475 = (15715475550474285507883124 : Int) * 140741563682983383387038475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH5)) = q11EdgeS001G030082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 4 1 q11EdgeS001G030082P05LogH5 q11EdgeS001G030082P05LogH4 q11EdgeS001G030082P05LogH5_exact hBridge32
theorem q11EdgeS001G030082P05LogH3_exact : hsum (q11EdgeS001G030082P05LogY ^ 2) 3 3 = q11EdgeS001G030082P05LogH3 := by
  have hBridge1 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt2 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge6 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge8 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogH3 = N3.frac (201030292191445328792681100986431428227622653807423) (1400578931671907783819641602591460930725701191033125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P05LogH4 = N3.frac (15715475550474285507883124) (140741563682983383387038475) := rfl
  have hInt19 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140741563682983383387038475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200082704524558254831377371798780132960814455861875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8613781126977607208761 : Int) * (15715475550474285507883124 : Int) * (200082704524558254831377371798780132960814455861875 : Int) = (135369666698153423043389883950185038115456849364 : Int) * 1421631956393771549364025 * 140741563682983383387038475 := rfl
  have hBridge23 : ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH4) = N3.frac (135369666698153423043389883950185038115456849364) (200082704524558254831377371798780132960814455861875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200082704524558254831377371798780132960814455861875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1400578931671907783819641602591460930725701191033125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200082704524558254831377371798780132960814455861875 + (135369666698153423043389883950185038115456849364 : Int) * 7) * (1400578931671907783819641602591460930725701191033125 : Int) = (201030292191445328792681100986431428227622653807423 : Int) * 7 * 200082704524558254831377371798780132960814455861875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH4)) = N3.frac (201030292191445328792681100986431428227622653807423) (1400578931671907783819641602591460930725701191033125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1400578931671907783819641602591460930725701191033125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1400578931671907783819641602591460930725701191033125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201030292191445328792681100986431428227622653807423 : Int) * 1400578931671907783819641602591460930725701191033125 = (201030292191445328792681100986431428227622653807423 : Int) * 1400578931671907783819641602591460930725701191033125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH4)) = q11EdgeS001G030082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 3 2 q11EdgeS001G030082P05LogH4 q11EdgeS001G030082P05LogH3 q11EdgeS001G030082P05LogH4_exact hBridge32
theorem q11EdgeS001G030082P05LogH2_exact : hsum (q11EdgeS001G030082P05LogY ^ 2) 2 4 = q11EdgeS001G030082P05LogH2 := by
  have hBridge1 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt2 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge6 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge8 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogH2 = N3.frac (57136169182879430770497286168984078651602640260732842793554589676220585504) (284443966673804678413457182304679559046769443275449824564883131089494046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P05LogH3 = N3.frac (201030292191445328792681100986431428227622653807423) (1400578931671907783819641602591460930725701191033125) := rfl
  have hInt19 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1400578931671907783819641602591460930725701191033125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8613781126977607208761 : Int) * (201030292191445328792681100986431428227622653807423 : Int) * (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) = (247375848118495087805849708048166842248751605642877880577963458321776129 : Int) * 1421631956393771549364025 * 1400578931671907783819641602591460930725701191033125 := rfl
  have hBridge23 : ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH3) = N3.frac (247375848118495087805849708048166842248751605642877880577963458321776129) (284443966673804678413457182304679559046769443275449824564883131089494046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 284443966673804678413457182304679559046769443275449824564883131089494046875 + (247375848118495087805849708048166842248751605642877880577963458321776129 : Int) * 5) * (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) = (57136169182879430770497286168984078651602640260732842793554589676220585504 : Int) * 5 * 284443966673804678413457182304679559046769443275449824564883131089494046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH3)) = N3.frac (57136169182879430770497286168984078651602640260732842793554589676220585504) (284443966673804678413457182304679559046769443275449824564883131089494046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57136169182879430770497286168984078651602640260732842793554589676220585504 : Int) * 284443966673804678413457182304679559046769443275449824564883131089494046875 = (57136169182879430770497286168984078651602640260732842793554589676220585504 : Int) * 284443966673804678413457182304679559046769443275449824564883131089494046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH3)) = q11EdgeS001G030082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 2 3 q11EdgeS001G030082P05LogH3 q11EdgeS001G030082P05LogH2 q11EdgeS001G030082P05LogH3_exact hBridge32
theorem q11EdgeS001G030082P05LogH1_exact : hsum (q11EdgeS001G030082P05LogY ^ 2) 1 5 = q11EdgeS001G030082P05LogH1 := by
  have hBridge1 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt2 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge6 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge8 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogH1 = N3.frac (135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169) (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P05LogH2 = N3.frac (57136169182879430770497286168984078651602640260732842793554589676220585504) (284443966673804678413457182304679559046769443275449824564883131089494046875) := rfl
  have hInt19 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (284443966673804678413457182304679559046769443275449824564883131089494046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8613781126977607208761 : Int) * (57136169182879430770497286168984078651602640260732842793554589676220585504 : Int) * (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) = (492158455775286413978704187700962290803260328431310825908038674719430846601875070834294578400544 : Int) * 1421631956393771549364025 * 284443966673804678413457182304679559046769443275449824564883131089494046875 := rfl
  have hBridge23 : ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH2) = N3.frac (492158455775286413978704187700962290803260328431310825908038674719430846601875070834294578400544) (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 + (492158455775286413978704187700962290803260328431310825908038674719430846601875070834294578400544 : Int) * 3) * (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) = (135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169 : Int) * 3 * 404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH2)) = N3.frac (135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169) (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169 : Int) * 404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 = (135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169 : Int) * 404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH2)) = q11EdgeS001G030082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 1 4 q11EdgeS001G030082P05LogH2 q11EdgeS001G030082P05LogH1 q11EdgeS001G030082P05LogH2_exact hBridge32
theorem q11EdgeS001G030082P05LogH0_exact : hsum (q11EdgeS001G030082P05LogY ^ 2) 0 6 = q11EdgeS001G030082P05LogH0 := by
  have hBridge1 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt2 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge6 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge8 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P05LogH0 = N3.frac (576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484) (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P05LogH1 = N3.frac (135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169) (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875) := rfl
  have hInt19 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8613781126977607208761 : Int) * (135283702731403853213734461425299573844677976937649018986732509421786009789793090990534437841291169 : Int) * (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) = (1165304205375415481314240940440339634462153155387922836949235522053106965365740309693505629361312923452347208038368731609 : Int) * 1421631956393771549364025 * 404374632826885700399267271712795834661624149827653124482473412241199736829573647759100429788671875 := rfl
  have hBridge23 : ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH1) = N3.frac (1165304205375415481314240940440339634462153155387922836949235522053106965365740309693505629361312923452347208038368731609) (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 + (1165304205375415481314240940440339634462153155387922836949235522053106965365740309693505629361312923452347208038368731609 : Int) * 1) * (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) = (576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484 : Int) * 1 * 574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH1)) = N3.frac (576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484) (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484 : Int) * 574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 = (576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484 : Int) * 574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P05LogY ^ 2) * q11EdgeS001G030082P05LogH1)) = q11EdgeS001G030082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 0 5 q11EdgeS001G030082P05LogH1 q11EdgeS001G030082P05LogH0 q11EdgeS001G030082P05LogH1_exact hBridge32
theorem q11EdgeS001G030082P05LogP0_exact : (q11EdgeS001G030082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P05LogP0 := by
  have hBridge1 : q11EdgeS001G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P05LogP1_exact : (q11EdgeS001G030082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P05LogP1 := by
  have hBridge1 : q11EdgeS001G030082P05LogP1 = N3.frac (8613781126977607208761) (1421631956393771549364025) := rfl
  have hBridge2 : q11EdgeS001G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt4 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge8 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge10 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8613781126977607208761 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1 * 1421631956393771549364025 := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogP0 * (q11EdgeS001G030082P05LogY ^ 2)) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8613781126977607208761 : Int) * 1421631956393771549364025 = (8613781126977607208761 : Int) * 1421631956393771549364025 := rfl
  have hBridge19 : (q11EdgeS001G030082P05LogP0 * (q11EdgeS001G030082P05LogY ^ 2)) = q11EdgeS001G030082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 0 q11EdgeS001G030082P05LogP0 q11EdgeS001G030082P05LogP1 q11EdgeS001G030082P05LogP0_exact hBridge19
theorem q11EdgeS001G030082P05LogP2_exact : (q11EdgeS001G030082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P05LogP2 := by
  have hBridge1 : q11EdgeS001G030082P05LogP2 = N3.frac (74197225303475616923889803144393473435155121) (2021037419439982372034114866654344777381964200625) := rfl
  have hBridge2 : q11EdgeS001G030082P05LogP1 = N3.frac (8613781126977607208761) (1421631956393771549364025) := rfl
  have hBridge3 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt4 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge8 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge10 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge9.trans hBridge8
  have hInt11 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2021037419439982372034114866654344777381964200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8613781126977607208761 : Int) * (8613781126977607208761 : Int) * (2021037419439982372034114866654344777381964200625 : Int) = (74197225303475616923889803144393473435155121 : Int) * 1421631956393771549364025 * 1421631956393771549364025 := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogP1 * (q11EdgeS001G030082P05LogY ^ 2)) = N3.frac (74197225303475616923889803144393473435155121) (2021037419439982372034114866654344777381964200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2021037419439982372034114866654344777381964200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2021037419439982372034114866654344777381964200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74197225303475616923889803144393473435155121 : Int) * 2021037419439982372034114866654344777381964200625 = (74197225303475616923889803144393473435155121 : Int) * 2021037419439982372034114866654344777381964200625 := rfl
  have hBridge19 : (q11EdgeS001G030082P05LogP1 * (q11EdgeS001G030082P05LogY ^ 2)) = q11EdgeS001G030082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 1 q11EdgeS001G030082P05LogP1 q11EdgeS001G030082P05LogP2 q11EdgeS001G030082P05LogP1_exact hBridge19
theorem q11EdgeS001G030082P05LogP3_exact : (q11EdgeS001G030082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P05LogP3 := by
  have hBridge1 : q11EdgeS001G030082P05LogP3 = N3.frac (639118658993183633586950003842018357624061830763293846171865215081) (2873171380543481600135931134390702616634034780560099238029122536257515625) := rfl
  have hBridge2 : q11EdgeS001G030082P05LogP2 = N3.frac (74197225303475616923889803144393473435155121) (2021037419439982372034114866654344777381964200625) := rfl
  have hBridge3 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt4 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge8 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge10 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge9.trans hBridge8
  have hInt11 : (2021037419439982372034114866654344777381964200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2873171380543481600135931134390702616634034780560099238029122536257515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74197225303475616923889803144393473435155121 : Int) * (8613781126977607208761 : Int) * (2873171380543481600135931134390702616634034780560099238029122536257515625 : Int) = (639118658993183633586950003842018357624061830763293846171865215081 : Int) * 2021037419439982372034114866654344777381964200625 * 1421631956393771549364025 := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogP2 * (q11EdgeS001G030082P05LogY ^ 2)) = N3.frac (639118658993183633586950003842018357624061830763293846171865215081) (2873171380543481600135931134390702616634034780560099238029122536257515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2873171380543481600135931134390702616634034780560099238029122536257515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2873171380543481600135931134390702616634034780560099238029122536257515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (639118658993183633586950003842018357624061830763293846171865215081 : Int) * 2873171380543481600135931134390702616634034780560099238029122536257515625 = (639118658993183633586950003842018357624061830763293846171865215081 : Int) * 2873171380543481600135931134390702616634034780560099238029122536257515625 := rfl
  have hBridge19 : (q11EdgeS001G030082P05LogP2 * (q11EdgeS001G030082P05LogY ^ 2)) = q11EdgeS001G030082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 2 q11EdgeS001G030082P05LogP2 q11EdgeS001G030082P05LogP3 q11EdgeS001G030082P05LogP2_exact hBridge19
theorem q11EdgeS001G030082P05LogP4_exact : (q11EdgeS001G030082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P05LogP4 := by
  have hBridge1 : q11EdgeS001G030082P05LogP4 = N3.frac (5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641) (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625) := rfl
  have hBridge2 : q11EdgeS001G030082P05LogP3 = N3.frac (639118658993183633586950003842018357624061830763293846171865215081) (2873171380543481600135931134390702616634034780560099238029122536257515625) := rfl
  have hBridge3 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt4 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge8 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge10 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge9.trans hBridge8
  have hInt11 : (2873171380543481600135931134390702616634034780560099238029122536257515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (639118658993183633586950003842018357624061830763293846171865215081 : Int) * (8613781126977607208761 : Int) * (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 : Int) = (5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641 : Int) * 2873171380543481600135931134390702616634034780560099238029122536257515625 * 1421631956393771549364025 := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogP3 * (q11EdgeS001G030082P05LogY ^ 2)) = N3.frac (5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641) (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641 : Int) * 4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 = (5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641 : Int) * 4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 := rfl
  have hBridge19 : (q11EdgeS001G030082P05LogP3 * (q11EdgeS001G030082P05LogY ^ 2)) = q11EdgeS001G030082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 3 q11EdgeS001G030082P05LogP3 q11EdgeS001G030082P05LogP4 q11EdgeS001G030082P05LogP3_exact hBridge19
theorem q11EdgeS001G030082P05LogP5_exact : (q11EdgeS001G030082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P05LogP5 := by
  have hBridge1 : q11EdgeS001G030082P05LogP5 = N3.frac (47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801) (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625) := rfl
  have hBridge2 : q11EdgeS001G030082P05LogP4 = N3.frac (5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641) (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625) := rfl
  have hBridge3 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt4 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge8 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge10 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge9.trans hBridge8
  have hInt11 : (4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5505228242734722353928769265556051178298915793891247275890943200931173619210445332524641 : Int) * (8613781126977607208761 : Int) * (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 : Int) = (47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801 : Int) * 4084592250776623236356235067806018531935597473006597216994680931729290271005794421809095250390625 * 1421631956393771549364025 := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogP4 * (q11EdgeS001G030082P05LogY ^ 2)) = N3.frac (47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801) (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801 : Int) * 5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 = (47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801 : Int) * 5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 := rfl
  have hBridge19 : (q11EdgeS001G030082P05LogP4 * (q11EdgeS001G030082P05LogY ^ 2)) = q11EdgeS001G030082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 4 q11EdgeS001G030082P05LogP4 q11EdgeS001G030082P05LogP5 q11EdgeS001G030082P05LogP4_exact hBridge19
theorem q11EdgeS001G030082P05LogP6_exact : (q11EdgeS001G030082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P05LogP6 := by
  have hBridge1 : q11EdgeS001G030082P05LogP6 = N3.frac (408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561) (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625) := rfl
  have hBridge2 : q11EdgeS001G030082P05LogP5 = N3.frac (47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801) (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625) := rfl
  have hBridge3 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hInt4 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge8 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge10 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge9.trans hBridge8
  have hInt11 : (5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47420831136972448853094041545856211198637516822693800087046922002691558818285960445303748325910960777263579801 : Int) * (8613781126977607208761 : Int) * (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 : Int) = (408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561 : Int) * 5806786872542409629684765851099210826200526320980098083774454038036524577626032216067689487757345116246415159851572265625 * 1421631956393771549364025 := rfl
  have hBridge15 : (q11EdgeS001G030082P05LogP5 * (q11EdgeS001G030082P05LogY ^ 2)) = N3.frac (408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561) (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561 : Int) * 8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 = (408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561 : Int) * 8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 := rfl
  have hBridge19 : (q11EdgeS001G030082P05LogP5 * (q11EdgeS001G030082P05LogY ^ 2)) = q11EdgeS001G030082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05LogY ^ 2) 5 q11EdgeS001G030082P05LogP5 q11EdgeS001G030082P05LogP6 q11EdgeS001G030082P05LogP5_exact hBridge19
def q11EdgeS001G030082P05LogPositive : QI := ⟨((933642529723 : Rat) / 1099511627776), ((933642529725 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P05LogPositive_exact : logPos q11EdgeS001G030082P05LogArgument q11EdgeS001G030082P05LogK = q11EdgeS001G030082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P05LogArgument q11EdgeS001G030082P05LogK q11EdgeS001G030082P05LogDown q11EdgeS001G030082P05LogUp q11EdgeS001G030082P05LogY q11EdgeS001G030082P05LogH0 q11EdgeS001G030082P05LogP6 q11EdgeS001G030082P05LogPositive
    q11EdgeS001G030082P05LogDown_exact q11EdgeS001G030082P05LogUp_exact q11EdgeS001G030082P05LogY_exact q11EdgeS001G030082P05LogH0_exact q11EdgeS001G030082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P05LogDown = N3.frac (642566271957) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G030082P05LogUp = N3.frac (1285132543915) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P05LogY = N3.frac (92810458069) (1192322085845) := rfl
  have hBridge7 : q11EdgeS001G030082P05LogH0 = N3.frac (576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484) (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875) := rfl
  have hBridge8 : q11EdgeS001G030082P05LogP6 = N3.frac (408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561) (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (642566271957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642566271956 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1192322085845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192322085844 rfl
  have hInt15 : (0 : Int) * 1192322085845 ≤ (92810458069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92810458069 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G030082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92810458069 : Int) * (576037204587073968820106060199262211428314258932417633130620185287669040150342929700394764917338479431847448033344023028484 : Int) * (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 : Int) = (53462276822512603042579866904256415258503773128001955444465649906606218153622879932929103062107755196389696518903331963136884674637396 : Int) * 1192322085845 * 574871900381698553338791819258821871793852105777029710293670949765615933184977189390701259287977166508395100825305654296875 := rfl
  have hBridge21 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0) = N3.frac (53462276822512603042579866904256415258503773128001955444465649906606218153622879932929103062107755196389696518903331963136884674637396) (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (53462276822512603042579866904256415258503773128001955444465649906606218153622879932929103062107755196389696518903331963136884674637396 : Int) * (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 : Int) = (106924553645025206085159733808512830517007546256003910888931299813212436307245759865858206124215510392779393037806663926273769349274792 : Int) * 1 * 685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) = N3.frac (106924553645025206085159733808512830517007546256003910888931299813212436307245759865858206124215510392779393037806663926273769349274792) (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9842754483411208347796512319696035312187754710118515540783287656261615266139945333251100674191920914490701833356660657410975904354553280939455074473876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92810458069 : Int) * (408472660273245347077724155562188197226978739538582276614271801067256750798758240700100576064033380711423954515125035206838389836561 : Int) * (9842754483411208347796512319696035312187754710118515540783287656261615266139945333251100674191920914490701833356660657410975904354553280939455074473876953125 : Int) = (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709 : Int) * 1192322085845 * 8255113781974135958429695139650913133243466770581361930943379971540541572865512848551943342696305746875705550020646868789257812185564297119140625 := rfl
  have hBridge31 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) = N3.frac (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709) (9842754483411208347796512319696035312187754710118515540783287656261615266139945333251100674191920914490701833356660657410975904354553280939455074473876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1192322085845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92810458069 : Int) * (92810458069 : Int) * (1421631956393771549364025 : Int) = (8613781126977607208761 : Int) * 1192322085845 * 1192322085845 := rfl
  have hBridge36 : (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) = N3.frac (8613781126977607208761) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G030082P05LogY ^ 2) = (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogY) := pow_two q11EdgeS001G030082P05LogY
  have hBridge38 : (q11EdgeS001G030082P05LogY ^ 2) = N3.frac (8613781126977607208761) (1421631956393771549364025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1421631956393771549364025 - (8613781126977607208761 : Int) * 1) * (1421631956393771549364025 : Int) = (1413018175266793942155264 : Int) * 1 * 1421631956393771549364025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2)) = N3.frac (1413018175266793942155264) (1421631956393771549364025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9842754483411208347796512319696035312187754710118515540783287656261615266139945333251100674191920914490701833356660657410975904354553280939455074473876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1421631956393771549364025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9783116450919486605826283735028301851957758533690222542424161801315633577270765692348189977754312868880643340704391054842406276547124508878910259200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1413018175266793942155264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709 : Int) * 1421631956393771549364025 * (9783116450919486605826283735028301851957758533690222542424161801315633577270765692348189977754312868880643340704391054842406276547124508878910259200000000000 : Int) = (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709 : Int) * 9842754483411208347796512319696035312187754710118515540783287656261615266139945333251100674191920914490701833356660657410975904354553280939455074473876953125 * (1413018175266793942155264 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))) = N3.frac (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709) (9783116450919486605826283735028301851957758533690222542424161801315633577270765692348189977754312868880643340704391054842406276547124508878910259200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9783116450919486605826283735028301851957758533690222542424161801315633577270765692348189977754312868880643340704391054842406276547124508878910259200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709 : Int) * (4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 : Int) = (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709 : Int) * 1 * 9783116450919486605826283735028301851957758533690222542424161801315633577270765692348189977754312868880643340704391054842406276547124508878910259200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2)))) = N3.frac (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709) (4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G030082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G030082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G030082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G030082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1285132543915 : Int) * 549755813888 - (642566271957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G030082P05LogUp - q11EdgeS001G030082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285132543914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (642566271957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1285132543914 : Int) = (1 : Int) * 1099511627776 * (642566271957 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G030082P05LogUp - q11EdgeS001G030082P05LogDown) / q11EdgeS001G030082P05LogDown) = N3.frac (1) (1285132543914) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (161421421440171528996133681627966980557303015805888671949998669721707954024967633923745134632946162336530615121622452404899703563027554396502019276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((106924553645025206085159733808512830517007546256003910888931299813212436307245759865858206124215510392779393037806663926273769349274792 : Int) * 4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 - (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709 : Int) * 685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375) * (161421421440171528996133681627966980557303015805888671949998669721707954024967633923745134632946162336530615121622452404899703563027554396502019276800000000000 : Int) = (25181056280450405237621211938253196606721743086463913897311346694229579041197759546206051173082581672947156720532238359513111446825722626217868995051006747451 : Int) * 685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 * 4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) = N3.frac (25181056280450405237621211938253196606721743086463913897311346694229579041197759546206051173082581672947156720532238359513111446825722626217868995051006747451) (161421421440171528996133681627966980557303015805888671949998669721707954024967633923745134632946162336530615121622452404899703563027554396502019276800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G030082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (161421421440171528996133681627966980557303015805888671949998669721707954024967633923745134632946162336530615121622452404899703563027554396502019276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((25181056280450405237621211938253196606721743086463913897311346694229579041197759546206051173082581672947156720532238359513111446825722626217868995051006747451 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 161421421440171528996133681627966980557303015805888671949998669721707954024967633923745134632946162336530615121622452404899703563027554396502019276800000000000) * (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 : Int) = (1338572846032070381371370203310452930361313438541302095096226558996875449484705802636160533237025433435829347339663527687732249543849067352547722938639531815078853219 : Int) * 161421421440171528996133681627966980557303015805888671949998669721707954024967633923745134632946162336530615121622452404899703563027554396502019276800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) + ((q11EdgeS001G030082P05LogK : Rat) * L2.lo)) = N3.frac (1338572846032070381371370203310452930361313438541302095096226558996875449484705802636160533237025433435829347339663527687732249543849067352547722938639531815078853219) (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((106924553645025206085159733808512830517007546256003910888931299813212436307245759865858206124215510392779393037806663926273769349274792 : Int) * 4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 + (37910534708622919367506469423752900800621212381500062791415432279921742118865333955764893718873715139533926319808175306356423121985620453660709 : Int) * 685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375) * (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 : Int) = (5036211256090581466582396210186290406740742155583350979465705139674762491945646876237179257024732431186520477146289519730043757279188430028784009200189670849 : Int) * 685432463356785870780927250890900736094552914607513638665885814326621403316278156673066530121509114702022522319407518690922486865234375 * 4891558225459743302913141867514150925978879266845111271212080900657816788635382846174094988877156434440321670352195527421203138273562254439455129600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) = N3.frac (5036211256090581466582396210186290406740742155583350979465705139674762491945646876237179257024732431186520477146289519730043757279188430028784009200189670849) (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285132543914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5036211256090581466582396210186290406740742155583350979465705139674762491945646876237179257024732431186520477146289519730043757279188430028784009200189670849 : Int) * 1285132543914 + (1 : Int) * 32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000) * (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 : Int) = (5036211256115702832032927313714217570671465189401022928538607554641750785436020569586871337044785635759568631205477568953871259008246740967725203440189670849 : Int) * 32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 * 1285132543914 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) + ((q11EdgeS001G030082P05LogUp - q11EdgeS001G030082P05LogDown) / q11EdgeS001G030082P05LogDown)) = N3.frac (5036211256115702832032927313714217570671465189401022928538607554641750785436020569586871337044785635759568631205477568953871259008246740967725203440189670849) (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G030082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5036211256115702832032927313714217570671465189401022928538607554641750785436020569586871337044785635759568631205477568953871259008246740967725203440189670849 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000) * (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 : Int) = (1338572846033321445069659715534652762154591920398422873669849548203760835792638829701102070992555844957064030641695711746255447428000761991470151900680246279829849501 : Int) * 32284284288034305799226736325593396111460603161177734389999733944341590804993526784749026926589232467306123024324490480979940712605510879300403855360000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) + ((q11EdgeS001G030082P05LogUp - q11EdgeS001G030082P05LogDown) / q11EdgeS001G030082P05LogDown)) + ((q11EdgeS001G030082P05LogK : Rat) * L2.hi)) = N3.frac (1338572846033321445069659715534652762154591920398422873669849548203760835792638829701102070992555844957064030641695711746255447428000761991470151900680246279829849501) (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933642529723 : Int) * 1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 ≤ (1338572846032070381371370203310452930361313438541302095096226558996875449484705802636160533237025433435829347339663527687732249543849067352547722938639531815078853219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714413004322425797757307202295894619424461746889049465865766480378490209644960002732620839740389112609517650122592111481916264664128952450034656899889724618067410944 rfl
  have hInt114 : (1338572846032070381371370203310452930361313438541302095096226558996875449484705802636160533237025433435829347339663527687732249543849067352547722938639531815078853219 : Int) * 1099511627776 < ((933642529723 : Int)+1) * 1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 861968064429249290095560782352220425080450516840332096145939278622564028880114547303952740659475753958164138174502150284682402943562008453305375100110275381932589055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) + ((q11EdgeS001G030082P05LogK : Rat) * L2.lo))) = N3.frac (933642529723) 1099511627776 := root129_rdn_cert (933642529723 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933642529725 : Int)-1) * 1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 < (1338572846033321445069659715534652762154591920398422873669849548203760835792638829701102070992555844957064030641695711746255447428000761991470151900680246279829849501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513591018928514842443446531780800297316500189276344224451491047879461341284819292555851577324415272767089204752777201975906442406930426195806700824286221157611339775 rfl
  have hInt118 : (1338572846033321445069659715534652762154591920398422873669849548203760835792638829701102070992555844957064030641695711746255447428000761991470151900680246279829849501 : Int) * 1099511627776 ≤ (933642529725 : Int) * 1576381068751675087852867984648115044504912263729381562011705759001054238525074550036573580399864866567681788297094261766598667607690960903340032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1062790049823160245409421452867314747188412074453037337560214711121592897240255257480722003075449593800592583544317059790692225200760534707533331175713778842388660224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) + ((q11EdgeS001G030082P05LogUp - q11EdgeS001G030082P05LogDown) / q11EdgeS001G030082P05LogDown)) + ((q11EdgeS001G030082P05LogK : Rat) * L2.hi))) = N3.frac (933642529725) 1099511627776 := root129_rup_cert (933642529725 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G030082P05LogPositive.lo = N3.frac (933642529723) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G030082P05LogPositive.hi = N3.frac (933642529725) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933642529723 : Int) * 1099511627776 = (933642529723 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) + ((q11EdgeS001G030082P05LogK : Rat) * L2.lo))) = q11EdgeS001G030082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933642529725 : Int) * 1099511627776 = (933642529725 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P05LogY * q11EdgeS001G030082P05LogP6) / ((1 : Rat) - (q11EdgeS001G030082P05LogY ^ 2))))) + ((q11EdgeS001G030082P05LogUp - q11EdgeS001G030082P05LogDown) / q11EdgeS001G030082P05LogDown)) + ((q11EdgeS001G030082P05LogK : Rat) * L2.hi))) = q11EdgeS001G030082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G030082P05LogValue : QI := ⟨((933642529723 : Rat) / 1099511627776), ((933642529725 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P05LogValue_exact : logI q11EdgeS001G030082P05LogArgument = q11EdgeS001G030082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P05LogArgument q11EdgeS001G030082P05LogK q11EdgeS001G030082P05LogPositive q11EdgeS001G030082P05LogValue q11EdgeS001G030082P05LogK_exact q11EdgeS001G030082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P05LogArgument = N3.frac (23513591586015386893030750403299419298649) (10058677403360180622001898626804506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10058677403360180622001898626804506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10058677403360180622001898626804506249999 rfl
  have hInt7 : (0 : Int) * 10058677403360180622001898626804506250000 < (23513591586015386893030750403299419298649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23513591586015386893030750403299419298648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P05LogPositive.lo = N3.frac (933642529723) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082P05LogPositive.hi = N3.frac (933642529725) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082P05LogValue.lo = N3.frac (933642529723) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082P05LogValue.hi = N3.frac (933642529725) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (933642529723 : Int) * 1099511627776 = (933642529723 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082P05LogPositive.lo = q11EdgeS001G030082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (933642529725 : Int) * 1099511627776 = (933642529725 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082P05LogPositive.hi = q11EdgeS001G030082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P05AtanMagnitude : Rat := ((8044192608730671847 : Rat) / 652355735000000000)
def q11EdgeS001G030082P05AtanReduced : Rat := ((652355735000000000 : Rat) / 8044192608730671847)
def q11EdgeS001G030082P05AtanRatio : Rat := ((652355735000000000 : Rat) / 8044192608730671847)
def q11EdgeS001G030082P05AtanDown : Rat := ((44583263415 : Rat) / 549755813888)
def q11EdgeS001G030082P05AtanUp : Rat := ((89166526831 : Rat) / 1099511627776)
def q11EdgeS001G030082P05AtanIndex : Nat := 0
theorem q11EdgeS001G030082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P05AtanArgument = q11EdgeS001G030082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P05AtanArgument = N3.frac (8044192608730671847) (652355735000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (652355735000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652355734999999999 rfl
  have hInt5 : (0 : Int) * 652355735000000000 ≤ (8044192608730671847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8044192608730671847 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P05AtanMagnitude = N3.frac (8044192608730671847) (652355735000000000) := rfl
  have hInt8 : (652355735000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (652355735000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8044192608730671847 : Int) * 652355735000000000 = (8044192608730671847 : Int) * 652355735000000000 := rfl
  have hBridge11 : q11EdgeS001G030082P05AtanArgument = q11EdgeS001G030082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P05AtanMagnitude = q11EdgeS001G030082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P05AtanMagnitude = N3.frac (8044192608730671847) (652355735000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (652355735000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652355734999999999 rfl
  have hInt5 : (1 : Int) * 652355735000000000 < (8044192608730671847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7391836873730671846 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (652355735000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 652355735000000000 * (8044192608730671847 : Int) = (652355735000000000 : Int) * 1 * (8044192608730671847 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P05AtanMagnitude) = N3.frac (652355735000000000) (8044192608730671847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P05AtanReduced = N3.frac (652355735000000000) (8044192608730671847) := rfl
  have hInt14 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (652355735000000000 : Int) * 8044192608730671847 = (652355735000000000 : Int) * 8044192608730671847 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P05AtanMagnitude) = q11EdgeS001G030082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P05AtanIndex_exact : atIdx q11EdgeS001G030082P05AtanReduced = q11EdgeS001G030082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P05AtanReduced = N3.frac (652355735000000000) (8044192608730671847) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8044192608730671847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8044192608730671846 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (652355735000000000 : Int) * 8 < (1 : Int) * 8044192608730671847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2825346728730671846 rfl
  have hBridge13 : q11EdgeS001G030082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P05AtanIndex]
theorem q11EdgeS001G030082P05AtanRatio_exact : (q11EdgeS001G030082P05AtanReduced - (q11EdgeS001G030082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P05AtanReduced * ((q11EdgeS001G030082P05AtanIndex : Rat) / 4)) = q11EdgeS001G030082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P05AtanReduced = N3.frac (652355735000000000) (8044192608730671847) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((652355735000000000 : Int) * 1 - (0 : Int) * 8044192608730671847) * (8044192608730671847 : Int) = (652355735000000000 : Int) * 8044192608730671847 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P05AtanReduced - ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (652355735000000000) (8044192608730671847) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (652355735000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8044192608730671847 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P05AtanReduced * ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P05AtanReduced * ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (652355735000000000 : Int) * 1 * (8044192608730671847 : Int) = (652355735000000000 : Int) * 8044192608730671847 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P05AtanReduced - ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P05AtanReduced * ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (652355735000000000) (8044192608730671847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P05AtanRatio = N3.frac (652355735000000000) (8044192608730671847) := rfl
  have hInt35 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8044192608730671847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (652355735000000000 : Int) * 8044192608730671847 = (652355735000000000 : Int) * 8044192608730671847 := rfl
  have hBridge38 : ((q11EdgeS001G030082P05AtanReduced - ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P05AtanReduced * ((q11EdgeS001G030082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P05AtanDown_exact : rdn q11EdgeS001G030082P05AtanRatio = q11EdgeS001G030082P05AtanDown := by
  have hBridge1 : q11EdgeS001G030082P05AtanRatio = N3.frac (652355735000000000) (8044192608730671847) := rfl
  have hInt2 : 0 < (8044192608730671847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89166526830 : Int) * 8044192608730671847 ≤ (652355735000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6787751870548844990 rfl
  have hInt4 : (652355735000000000 : Int) * 1099511627776 < ((89166526830 : Int)+1) * 8044192608730671847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256440738181826856 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P05AtanRatio) = N3.frac (89166526830) 1099511627776 := root129_rdn_cert (89166526830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89166526830 : Int) * 549755813888 = (44583263415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P05AtanRatio) = q11EdgeS001G030082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P05AtanUp_exact : rup q11EdgeS001G030082P05AtanRatio = q11EdgeS001G030082P05AtanUp := by
  have hBridge1 : q11EdgeS001G030082P05AtanRatio = N3.frac (652355735000000000) (8044192608730671847) := rfl
  have hInt2 : 0 < (8044192608730671847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89166526831 : Int)-1) * 8044192608730671847 < (652355735000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6787751870548844989 rfl
  have hInt4 : (652355735000000000 : Int) * 1099511627776 ≤ (89166526831 : Int) * 8044192608730671847 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1256440738181826857 rfl
  have hBridge5 : (rup q11EdgeS001G030082P05AtanRatio) = N3.frac (89166526831) 1099511627776 := root129_rup_cert (89166526831 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P05AtanUp = N3.frac (89166526831) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89166526831 : Int) * 1099511627776 = (89166526831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P05AtanRatio) = q11EdgeS001G030082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P05AtanH0 : Rat := ((193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G030082P05AtanH1 : Rat := ((639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G030082P05AtanH2 : Rat := ((2115802813558063247788243167664134916767986806900485780957327582357393293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G030082P05AtanH3 : Rat := ((999670404589386042125572606561390197556756346471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G030082P05AtanH4 : Rat := ((3306656997549648733281959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G030082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P05AtanP1 : Rat := ((1987667376731277462225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G030082P05AtanP2 : Rat := ((3950821600521798085472176469958236301950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G030082P05AtanP3 : Rat := ((7852919206642429425085597964788787229684560469937321867252640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G030082P05AtanP4 : Rat := ((15608991319149622294116515235047930940136788850452857008069794660062259369179937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G030082P05AtanP5 : Rat := ((31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G030082P05AtanP6 : Rat := ((61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G030082P05AtanH6_exact : hsum (-q11EdgeS001G030082P05AtanDown ^ 2) 6 0 = q11EdgeS001G030082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge8 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (-1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P05AtanH5_exact : hsum (-q11EdgeS001G030082P05AtanDown ^ 2) 5 1 = q11EdgeS001G030082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge8 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (-1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1987667376731277462225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH6)) = q11EdgeS001G030082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P05AtanDown ^ 2) 5 0 q11EdgeS001G030082P05AtanH6 q11EdgeS001G030082P05AtanH5 q11EdgeS001G030082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d95971ece164ca31 : q11EdgeS001G030082P05AtanH4 = N3.frac (3306656997549648733281959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanH4_exact : hsum (-q11EdgeS001G030082P05AtanDown ^ 2) 4 2 = q11EdgeS001G030082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge8 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (-1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P05AtanH4 = N3.frac (3306656997549648733281959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d95971ece164ca31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1987667376731277462225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1987667376731277462225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH5) = N3.frac (-1987667376731277462225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1987667376731277462225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306656997549648733281959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH5)) = N3.frac (3306656997549648733281959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306656997549648733281959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306656997549648733281959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH5)) = q11EdgeS001G030082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P05AtanDown ^ 2) 4 1 q11EdgeS001G030082P05AtanH5 q11EdgeS001G030082P05AtanH4 q11EdgeS001G030082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1546a4759e614530 : q11EdgeS001G030082P05AtanH3 = N3.frac (999670404589386042125572606561390197556756346471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanH3_exact : hsum (-q11EdgeS001G030082P05AtanDown ^ 2) 3 3 = q11EdgeS001G030082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge8 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (-1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P05AtanH3 = N3.frac (999670404589386042125572606561390197556756346471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1546a4759e614530
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P05AtanH4 = N3.frac (3306656997549648733281959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d95971ece164ca31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1987667376731277462225 : Int) * (3306656997549648733281959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-730281582229959162780102275864911208099610975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH4) = N3.frac (-730281582229959162780102275864911208099610975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-730281582229959162780102275864911208099610975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999670404589386042125572606561390197556756346471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH4)) = N3.frac (999670404589386042125572606561390197556756346471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999670404589386042125572606561390197556756346471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999670404589386042125572606561390197556756346471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH4)) = q11EdgeS001G030082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P05AtanDown ^ 2) 3 2 q11EdgeS001G030082P05AtanH4 q11EdgeS001G030082P05AtanH3 q11EdgeS001G030082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_278e9d409d194bb7 : q11EdgeS001G030082P05AtanH2 = N3.frac (2115802813558063247788243167664134916767986806900485780957327582357393293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanH2_exact : hsum (-q11EdgeS001G030082P05AtanDown ^ 2) 2 4 = q11EdgeS001G030082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge8 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (-1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P05AtanH2 = N3.frac (2115802813558063247788243167664134916767986806900485780957327582357393293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_278e9d409d194bb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P05AtanH3 = N3.frac (999670404589386042125572606561390197556756346471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1546a4759e614530
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1987667376731277462225 : Int) * (999670404589386042125572606561390197556756346471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1987012250686079748332327583437784517390951305598655606545975714557975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH3) = N3.frac (-1987012250686079748332327583437784517390951305598655606545975714557975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1987012250686079748332327583437784517390951305598655606545975714557975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2115802813558063247788243167664134916767986806900485780957327582357393293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH3)) = N3.frac (2115802813558063247788243167664134916767986806900485780957327582357393293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2115802813558063247788243167664134916767986806900485780957327582357393293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2115802813558063247788243167664134916767986806900485780957327582357393293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH3)) = q11EdgeS001G030082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P05AtanDown ^ 2) 2 3 q11EdgeS001G030082P05AtanH3 q11EdgeS001G030082P05AtanH2 q11EdgeS001G030082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_653ac659c61e18ae : q11EdgeS001G030082P05AtanH1 = N3.frac (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanH1_exact : hsum (-q11EdgeS001G030082P05AtanDown ^ 2) 1 5 = q11EdgeS001G030082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge8 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (-1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P05AtanH1 = N3.frac (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_653ac659c61e18ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P05AtanH2 = N3.frac (2115802813558063247788243167664134916767986806900485780957327582357393293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_278e9d409d194bb7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1987667376731277462225 : Int) * (2115802813558063247788243167664134916767986806900485780957327582357393293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-841102445621122342288110083049905381432565300071722451326646088722983113268323683654255171385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH2) = N3.frac (-841102445621122342288110083049905381432565300071722451326646088722983113268323683654255171385) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-841102445621122342288110083049905381432565300071722451326646088722983113268323683654255171385 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH2)) = N3.frac (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH2)) = q11EdgeS001G030082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P05AtanDown ^ 2) 1 4 q11EdgeS001G030082P05AtanH2 q11EdgeS001G030082P05AtanH1 q11EdgeS001G030082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ddb5027b5cf03663 : q11EdgeS001G030082P05AtanH0 = N3.frac (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanH0_exact : hsum (-q11EdgeS001G030082P05AtanDown ^ 2) 0 6 = q11EdgeS001G030082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge8 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (-1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P05AtanH0 = N3.frac (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ddb5027b5cf03663
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P05AtanH1 = N3.frac (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_653ac659c61e18ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1987667376731277462225 : Int) * (639941543311222868693513292309660880826047023714871798606653670336608077555153319385631299697237 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-423996976218261179510736365575280474720290339286926276431204532645009933765897536696632066481262005070745294734790775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH1) = N3.frac (-423996976218261179510736365575280474720290339286926276431204532645009933765897536696632066481262005070745294734790775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-423996976218261179510736365575280474720290339286926276431204532645009933765897536696632066481262005070745294734790775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH1)) = N3.frac (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P05AtanDown ^ 2)) * q11EdgeS001G030082P05AtanH1)) = q11EdgeS001G030082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P05AtanDown ^ 2) 0 5 q11EdgeS001G030082P05AtanH1 q11EdgeS001G030082P05AtanH0 q11EdgeS001G030082P05AtanH1_exact hBridge33
theorem q11EdgeS001G030082P05AtanP0_exact : (q11EdgeS001G030082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38cb0fbf5490de8d : q11EdgeS001G030082P05AtanP1 = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanP1_exact : (q11EdgeS001G030082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P05AtanP1 = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38cb0fbf5490de8d
  have hBridge2 : q11EdgeS001G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge10 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1987667376731277462225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05AtanP0 * (q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1987667376731277462225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1987667376731277462225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P05AtanP0 * (q11EdgeS001G030082P05AtanDown ^ 2)) = q11EdgeS001G030082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05AtanDown ^ 2) 0 q11EdgeS001G030082P05AtanP0 q11EdgeS001G030082P05AtanP1 q11EdgeS001G030082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_67c2410b6268a1b5 : q11EdgeS001G030082P05AtanP2 = N3.frac (3950821600521798085472176469958236301950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanP2_exact : (q11EdgeS001G030082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P05AtanP2 = N3.frac (3950821600521798085472176469958236301950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67c2410b6268a1b5
  have hBridge2 : q11EdgeS001G030082P05AtanP1 = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38cb0fbf5490de8d
  have hBridge3 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge10 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1987667376731277462225 : Int) * (1987667376731277462225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3950821600521798085472176469958236301950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05AtanP1 * (q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (3950821600521798085472176469958236301950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3950821600521798085472176469958236301950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3950821600521798085472176469958236301950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P05AtanP1 * (q11EdgeS001G030082P05AtanDown ^ 2)) = q11EdgeS001G030082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05AtanDown ^ 2) 1 q11EdgeS001G030082P05AtanP1 q11EdgeS001G030082P05AtanP2 q11EdgeS001G030082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff37d5027a246a28 : q11EdgeS001G030082P05AtanP3 = N3.frac (7852919206642429425085597964788787229684560469937321867252640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanP3_exact : (q11EdgeS001G030082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P05AtanP3 = N3.frac (7852919206642429425085597964788787229684560469937321867252640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff37d5027a246a28
  have hBridge2 : q11EdgeS001G030082P05AtanP2 = N3.frac (3950821600521798085472176469958236301950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67c2410b6268a1b5
  have hBridge3 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge10 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3950821600521798085472176469958236301950625 : Int) * (1987667376731277462225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7852919206642429425085597964788787229684560469937321867252640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05AtanP2 * (q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (7852919206642429425085597964788787229684560469937321867252640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7852919206642429425085597964788787229684560469937321867252640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7852919206642429425085597964788787229684560469937321867252640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P05AtanP2 * (q11EdgeS001G030082P05AtanDown ^ 2)) = q11EdgeS001G030082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05AtanDown ^ 2) 2 q11EdgeS001G030082P05AtanP2 q11EdgeS001G030082P05AtanP3 q11EdgeS001G030082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_84c11db12c87c6c5 : q11EdgeS001G030082P05AtanP4 = N3.frac (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanP4_exact : (q11EdgeS001G030082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P05AtanP4 = N3.frac (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84c11db12c87c6c5
  have hBridge2 : q11EdgeS001G030082P05AtanP3 = N3.frac (7852919206642429425085597964788787229684560469937321867252640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff37d5027a246a28
  have hBridge3 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge10 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7852919206642429425085597964788787229684560469937321867252640625 : Int) * (1987667376731277462225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05AtanP3 * (q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P05AtanP3 * (q11EdgeS001G030082P05AtanDown ^ 2)) = q11EdgeS001G030082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05AtanDown ^ 2) 3 q11EdgeS001G030082P05AtanP3 q11EdgeS001G030082P05AtanP4 q11EdgeS001G030082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c96c6228e6a95cf8 : q11EdgeS001G030082P05AtanP5 = N3.frac (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanP5_exact : (q11EdgeS001G030082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P05AtanP5 = N3.frac (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c96c6228e6a95cf8
  have hBridge2 : q11EdgeS001G030082P05AtanP4 = N3.frac (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84c11db12c87c6c5
  have hBridge3 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge10 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15608991319149622294116515235047930940136788850452857008069794660062259369179937890625 : Int) * (1987667376731277462225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05AtanP4 * (q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P05AtanP4 * (q11EdgeS001G030082P05AtanDown ^ 2)) = q11EdgeS001G030082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05AtanDown ^ 2) 4 q11EdgeS001G030082P05AtanP4 q11EdgeS001G030082P05AtanP5 q11EdgeS001G030082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49f6743c9ac831cd : q11EdgeS001G030082P05AtanP6 = N3.frac (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanP6_exact : (q11EdgeS001G030082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P05AtanP6 = N3.frac (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_49f6743c9ac831cd
  have hBridge2 : q11EdgeS001G030082P05AtanP5 = N3.frac (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c96c6228e6a95cf8
  have hBridge3 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44583263415 : Int) * (44583263415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987667376731277462225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P05AtanDown ^ 2) = (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanDown) := pow_two q11EdgeS001G030082P05AtanDown
  have hBridge10 : (q11EdgeS001G030082P05AtanDown ^ 2) = N3.frac (1987667376731277462225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31025482828755411856497464911820551935557304489585976045853139891686848861656488010895203110039369619140625 : Int) * (1987667376731277462225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P05AtanP5 * (q11EdgeS001G030082P05AtanDown ^ 2)) = N3.frac (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P05AtanP5 * (q11EdgeS001G030082P05AtanDown ^ 2)) = q11EdgeS001G030082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P05AtanDown ^ 2) 5 q11EdgeS001G030082P05AtanP5 q11EdgeS001G030082P05AtanP6 q11EdgeS001G030082P05AtanP5_exact hBridge19
def q11EdgeS001G030082P05AtanSeries : QI := ⟨((33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Rat) / (1001 * 2 ^ 507)), ((33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G030082P05AtanShifted : QI := ⟨((33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Rat) / (1001 * 2 ^ 507)), ((33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G030082P05AtanPositive : QI := ⟨((59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469 : Rat) / (95462799072265625 * 2 ^ 507)), ((59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G030082P05AtanValue : QI := ⟨((819068501831 : Rat) / 549755813888), ((102383562729 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_53f373102f66cad5 : q11EdgeS001G030082P05AtanSeries.lo = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_758b078828ffc6d9 : q11EdgeS001G030082P05AtanSeries.hi = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanSeries_exact : atser q11EdgeS001G030082P05AtanRatio = q11EdgeS001G030082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P05AtanRatio q11EdgeS001G030082P05AtanDown q11EdgeS001G030082P05AtanUp q11EdgeS001G030082P05AtanH0 q11EdgeS001G030082P05AtanP6 q11EdgeS001G030082P05AtanSeries
    q11EdgeS001G030082P05AtanDown_exact q11EdgeS001G030082P05AtanUp_exact q11EdgeS001G030082P05AtanH0_exact q11EdgeS001G030082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P05AtanDown = N3.frac (44583263415) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G030082P05AtanUp = N3.frac (89166526831) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P05AtanH0 = N3.frac (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ddb5027b5cf03663
  have hBridge7 : q11EdgeS001G030082P05AtanP6 = N3.frac (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_49f6743c9ac831cd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44583263415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44583263415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (44583263415 : Int) * (193749089559613732378600373247932448356712664785566794903217985363477906956172356356352872037591602272824317441497198473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (8637966696252685376286454949529891449213204617601518907247446872625550046359893023576529702743734186321239240511848451506294765295 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanH0) = N3.frac (8637966696252685376286454949529891449213204617601518907247446872625550046359893023576529702743734186321239240511848451506294765295) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44583263415 : Int) * (61668340066053563177921176469584569866483025136481533701665797753631247465598008747950814439032575348306883103673921035400390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2749375849530664506660604322650188613976884089285822543304566285546257178533807174509365501599174764519401143668707175787165155228271484375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanP6) = N3.frac (2749375849530664506660604322650188613976884089285822543304566285546257178533807174509365501599174764519401143668707175787165155228271484375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2749375849530664506660604322650188613976884089285822543304566285546257178533807174509365501599174764519401143668707175787165155228271484375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2749375849530664506660604322650188613976884089285822543304566285546257178533807174509365501599174764519401143668707175787165155228271484375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanP6) / (13 : Rat)) = N3.frac (2749375849530664506660604322650188613976884089285822543304566285546257178533807174509365501599174764519401143668707175787165155228271484375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((8637966696252685376286454949529891449213204617601518907247446872625550046359893023576529702743734186321239240511848451506294765295 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2749375849530664506660604322650188613976884089285822543304566285546257178533807174509365501599174764519401143668707175787165155228271484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanH0) - ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanP6) / (13 : Rat))) = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((8637966696252685376286454949529891449213204617601518907247446872625550046359893023576529702743734186321239240511848451506294765295 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2749375849530664506660604322650188613976884089285822543304566285546257178533807174509365501599174764519401143668707175787165155228271484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (33938648146231443485624767931540570702733903093436980383145437519541603782016701156004040515750355842276242587663292160209991961347076552758474094551923115 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanH0) + ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanP6) / (13 : Rat))) = N3.frac (33938648146231443485624767931540570702733903093436980383145437519541603782016701156004040515750355842276242587663292160209991961347076552758474094551923115) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89166526831 : Int) * 549755813888 - (44583263415 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G030082P05AtanUp - q11EdgeS001G030082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((33938648146231443485624767931540570702733903093436980383145437519541603782016701156004040515750355842276242587663292160209991961347076552758474094551923115 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanH0) + ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P05AtanUp - q11EdgeS001G030082P05AtanDown)) = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P05AtanSeries.lo = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53f373102f66cad5
  have hBridge52 : q11EdgeS001G030082P05AtanSeries.hi = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_758b078828ffc6d9
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanH0) - ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanP6) / (13 : Rat))) = q11EdgeS001G030082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanH0) + ((q11EdgeS001G030082P05AtanDown * q11EdgeS001G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P05AtanUp - q11EdgeS001G030082P05AtanDown)) = q11EdgeS001G030082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d5681ef0e16f60c : q11EdgeS001G030082P05AtanShifted.lo = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6c0c9951f57542f : q11EdgeS001G030082P05AtanShifted.hi = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanShifted_exact : atanS q11EdgeS001G030082P05AtanReduced = q11EdgeS001G030082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P05AtanReduced q11EdgeS001G030082P05AtanRatio q11EdgeS001G030082P05AtanIndex q11EdgeS001G030082P05AtanSeries q11EdgeS001G030082P05AtanShifted
    q11EdgeS001G030082P05AtanIndex_exact q11EdgeS001G030082P05AtanRatio_exact q11EdgeS001G030082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P05AtanSeries.lo = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53f373102f66cad5
  have hBridge5 : q11EdgeS001G030082P05AtanSeries.hi = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_758b078828ffc6d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P05AtanSeries.lo) = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P05AtanSeries.hi) = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P05AtanShifted.lo = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d5681ef0e16f60c
  have hBridge17 : q11EdgeS001G030082P05AtanShifted.hi = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6c0c9951f57542f
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P05AtanSeries.lo) = q11EdgeS001G030082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P05AtanSeries.hi) = q11EdgeS001G030082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2fea8012bc7dc78 : q11EdgeS001G030082P05AtanPositive.lo = N3.frac (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30550561afda4f92 : q11EdgeS001G030082P05AtanPositive.hi = N3.frac (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P05AtanPositive_exact : atanP q11EdgeS001G030082P05AtanMagnitude = q11EdgeS001G030082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P05AtanMagnitude q11EdgeS001G030082P05AtanReduced q11EdgeS001G030082P05AtanShifted q11EdgeS001G030082P05AtanPositive
    q11EdgeS001G030082P05AtanReduced_exact q11EdgeS001G030082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P05AtanMagnitude = N3.frac (8044192608730671847) (652355735000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (652355735000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652355734999999999 rfl
  have hInt7 : (1 : Int) * 652355735000000000 < (8044192608730671847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7391836873730671846 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P05AtanShifted.lo = N3.frac (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d5681ef0e16f60c
  have hBridge24 : q11EdgeS001G030082P05AtanShifted.hi = N3.frac (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6c0c9951f57542f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (33938648146612897379529346572118326907204479200865489506779182163341654577498268186101524083345622737926456877596273942198825949325389958966355878437616043 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P05AtanShifted.hi) = N3.frac (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (33938648146231020081743940209206544969668214964390427942995687502869934878808727032398546309445481399988996314749556172433866980442005329324568940743329365 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P05AtanShifted.lo) = N3.frac (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P05AtanPositive.lo = N3.frac (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2fea8012bc7dc78
  have hBridge46 : q11EdgeS001G030082P05AtanPositive.hi = N3.frac (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30550561afda4f92
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P05AtanShifted.hi) = q11EdgeS001G030082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P05AtanShifted.lo) = q11EdgeS001G030082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P05AtanValue_exact : atanI q11EdgeS001G030082P05AtanArgument = q11EdgeS001G030082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P05AtanArgument q11EdgeS001G030082P05AtanMagnitude q11EdgeS001G030082P05AtanPositive q11EdgeS001G030082P05AtanValue
    q11EdgeS001G030082P05AtanMagnitude_exact q11EdgeS001G030082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P05AtanArgument = N3.frac (8044192608730671847) (652355735000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (652355735000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652355734999999999 rfl
  have hInt7 : (0 : Int) * 652355735000000000 ≤ (8044192608730671847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8044192608730671847 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P05AtanPositive.lo = N3.frac (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2fea8012bc7dc78
  have hBridge10 : q11EdgeS001G030082P05AtanPositive.hi = N3.frac (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30550561afda4f92
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1638137003662 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22498217401879232132682057180702008315462293082304980811933903278426824804563626503070566469352133076654901081788180251711474811096419791394690124068531749133473697234944 rfl
  have hInt13 : (59592603568674417470903564554685773455398289230757647548869023176385191814356901480281505646822829324290499746079804385389002117726674681700826885653462741785390000358469 : Int) * 1099511627776 < ((1638137003662 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17500122423609513129564071805191872926833345200032761549794303013861138210586266434406891567979776851421729421284178526123321011687165150577744642984268250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P05AtanPositive.lo) = N3.frac (1638137003662) 1099511627776 := root129_rdn_cert (1638137003662 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1638137003664 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22542614736546711759398084278510954271949257766125959694275451337170745792570415040698287450521118273001976098654738495954985974084564367001613658672903023354471207927807 rfl
  have hInt17 : (59592603568710836128195212591828943455964916168991089348477212208067086948846353550113361890836504255318663533425155128587597452180530645744742813628911607314038795287483 : Int) * 1099511627776 ≤ (1638137003664 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17455725088942033502848044707382926970346380516211782667452754955117217222579477896779170586810791655074654404417620281879809848699020574970821108379896976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G030082P05AtanPositive.hi) = N3.frac (1638137003664) 1099511627776 := root129_rup_cert (1638137003664 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P05AtanValue.lo = N3.frac (819068501831) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G030082P05AtanValue.hi = N3.frac (102383562729) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638137003662 : Int) * 549755813888 = (819068501831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P05AtanPositive.lo) = q11EdgeS001G030082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638137003664 : Int) * 68719476736 = (102383562729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P05AtanPositive.hi) = q11EdgeS001G030082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P05 : EV := ⟨⟨((-190431780979 : Rat) / 274877906944), ((-761727123913 : Rat) / 1099511627776)⟩, ⟨((933642529723 : Rat) / 2199023255552), ((933642529725 : Rat) / 2199023255552)⟩, ⟨((819068501831 : Rat) / 549755813888), ((102383562729 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G030082P05AtU_exact : edge q11EdgeS001G030082P05U q11EdgeS001G030082Y = q11EdgeS001G030082P05 := by
  refine q11Edge082_exact q11EdgeS001G030082P05U q11EdgeS001G030082Y q11EdgeS001G030082P05LogArgument q11EdgeS001G030082P05AtanArgument q11EdgeS001G030082P05LogValue q11EdgeS001G030082P05AtanValue q11EdgeS001G030082P05
    q11EdgeS001G030082P05LogArgument_exact q11EdgeS001G030082P05AtanArgument_exact q11EdgeS001G030082P05LogValue_exact q11EdgeS001G030082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P05U = N3.frac (152839659565882765093) (100292957895159222500) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (100292957895159222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100292957895159222499 rfl
  have hInt18 : (0 : Int) * 100292957895159222500 ≤ (152839659565882765093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152839659565882765093 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P05LogValue.lo = N3.frac (933642529723) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082P05LogValue.hi = N3.frac (933642529725) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (933642529723 : Int) * (2199023255552 : Int) = (933642529723 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.lo) = N3.frac (933642529723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (933642529725 : Int) * (2199023255552 : Int) = (933642529725 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.hi) = N3.frac (933642529725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P05AtanValue.lo = N3.frac (819068501831) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G030082P05AtanValue.hi = N3.frac (102383562729) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((933642529723 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265380725829 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1265380725829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (152839659565882765093 : Int) * (-1265380725829 : Int) * (220546546779552694963347128320000 : Int) = (-193400359356933996338501844687097 : Int) * 100292957895159222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.lo) - (1 : Rat))) = N3.frac (-193400359356933996338501844687097) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (819068501831 : Int) * (172301989671525542940114944 : Int) = (31725489550059081765359375 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.lo) = N3.frac (31725489550059081765359375) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193400359356933996338501844687097 : Int) * 172301989671525542940114944 + (31725489550059081765359375 : Int) * 220546546779552694963347128320000) * (220546546779552694963347128320000 : Int) = (-152791732732858371678841844687097 : Int) * 220546546779552694963347128320000 * 172301989671525542940114944 := rfl
  have hBridge57 : ((q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.lo)) = N3.frac (-152791732732858371678841844687097) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((933642529725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265380725827 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1265380725827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (152839659565882765093 : Int) * (-1265380725827 : Int) * (220546546779552694963347128320000 : Int) = (-193400359356628317019370079156911 : Int) * 100292957895159222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.hi) - (1 : Rat))) = N3.frac (-193400359356628317019370079156911) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21537748708940692867514368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (102383562729 : Int) * (21537748708940692867514368 : Int) = (3965686193762226923390625 : Int) * 40117183158063689 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.hi) = N3.frac (3965686193762226923390625) (21537748708940692867514368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21537748708940692867514368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-193400359356628317019370079156911 : Int) * 21537748708940692867514368 + (3965686193762226923390625 : Int) * 220546546779552694963347128320000) * (220546546779552694963347128320000 : Int) = (-152791732732503113323850079156911 : Int) * 220546546779552694963347128320000 * 21537748708940692867514368 := rfl
  have hBridge77 : ((q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.hi)) = N3.frac (-152791732732503113323850079156911) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220546546779552694963347128320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-761727123916 : Int) * 220546546779552694963347128320000 ≤ (-152791732732858371678841844687097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173577205525052541558793047113728 rfl
  have hInt80 : (-152791732732858371678841844687097 : Int) * 1099511627776 < ((-761727123916 : Int)+1) * 220546546779552694963347128320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46969341254500153404554081206271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.lo))) = N3.frac (-761727123916) 1099511627776 := root129_rdn_cert (-761727123916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220546546779552694963347128320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-761727123913 : Int)-1) * 220546546779552694963347128320000 < (-152791732732503113323850079156911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123094804143967324803035314520063 rfl
  have hInt84 : (-152791732732503113323850079156911 : Int) * 1099511627776 ≤ (-761727123913 : Int) * 220546546779552694963347128320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97451742635585370160311813799936 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.hi))) = N3.frac (-761727123913) 1099511627776 := root129_rup_cert (-761727123913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P05.g.lo = N3.frac (-190431780979) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-761727123916 : Int) * 274877906944 = (-190431780979 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.lo))) = q11EdgeS001G030082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P05.g.hi = N3.frac (-761727123913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-761727123913 : Int) * 1099511627776 = (-761727123913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P05AtanValue.hi))) = q11EdgeS001G030082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P05.l.lo = N3.frac (933642529723) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (933642529723 : Int) * 2199023255552 = (933642529723 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.lo) = q11EdgeS001G030082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P05.l.hi = N3.frac (933642529725) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (933642529725 : Int) * 2199023255552 = (933642529725 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P05LogValue.hi) = q11EdgeS001G030082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P05.a.lo = N3.frac (819068501831) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819068501831 : Int) * 549755813888 = (819068501831 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G030082P05AtanValue.lo = q11EdgeS001G030082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P05.a.hi = N3.frac (102383562729) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (102383562729 : Int) * 68719476736 = (102383562729 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G030082P05AtanValue.hi = q11EdgeS001G030082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P05_exact : edge (q11EdgeS001G030082X - pinnedEdge 5) q11EdgeS001G030082Y = q11EdgeS001G030082P05 := by
  rw [q11EdgeS001G030082P05U_exact]
  exact q11EdgeS001G030082P05AtU_exact

end Li2Lean.P0.Q11Data
end
