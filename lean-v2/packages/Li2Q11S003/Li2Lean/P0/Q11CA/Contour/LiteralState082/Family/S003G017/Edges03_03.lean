/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082P03U : Rat := ((2210870711007728900871 : Rat) / 1270484118927078301250)
def q11EdgeS003G017082P03LogArgument : Rat := ((5022225260873684871609298564470673744558641 : Rat) / 1614129896445914440620563271648585751562500)
def q11EdgeS003G017082P03AtanArgument : Rat := ((736956903669242966957 : Rat) / 122145614412500000000)
theorem q11EdgeS003G017082P03U_exact : q11EdgeS003G017082X - pinnedEdge 3 = q11EdgeS003G017082P03U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (20 : Int) * 5081936475708313205000) * (1270484118927078301250 : Int) = (2210870711007728900871 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 3) = N3.frac (2210870711007728900871) (1270484118927078301250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P03U = N3.frac (2210870711007728900871) (1270484118927078301250) := rfl
  have hInt9 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2210870711007728900871 : Int) * 1270484118927078301250 = (2210870711007728900871 : Int) * 1270484118927078301250 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 3) = q11EdgeS003G017082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P03LogArgument_exact : q11EdgeS003G017082P03U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P03LogArgument := by
  have hBridge1 : q11EdgeS003G017082P03U = N3.frac (2210870711007728900871) (1270484118927078301250) := rfl
  have hInt2 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210870711007728900871 : Int) * (2210870711007728900871 : Int) * (1614129896445914440620563271648585751562500 : Int) = (4887949300791820722127892314470673744558641 : Int) * 1270484118927078301250 * 1270484118927078301250 := rfl
  have hBridge6 : (q11EdgeS003G017082P03U * q11EdgeS003G017082P03U) = N3.frac (4887949300791820722127892314470673744558641) (1614129896445914440620563271648585751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03U ^ 2) = (q11EdgeS003G017082P03U * q11EdgeS003G017082P03U) := pow_two q11EdgeS003G017082P03U
  have hBridge8 : (q11EdgeS003G017082P03U ^ 2) = N3.frac (4887949300791820722127892314470673744558641) (1614129896445914440620563271648585751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4887949300791820722127892314470673744558641 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 1614129896445914440620563271648585751562500) * (1614129896445914440620563271648585751562500 : Int) = (5022225260873684871609298564470673744558641 : Int) * 1614129896445914440620563271648585751562500 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P03U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (5022225260873684871609298564470673744558641) (1614129896445914440620563271648585751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P03LogArgument = N3.frac (5022225260873684871609298564470673744558641) (1614129896445914440620563271648585751562500) := rfl
  have hInt23 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5022225260873684871609298564470673744558641 : Int) * 1614129896445914440620563271648585751562500 = (5022225260873684871609298564470673744558641 : Int) * 1614129896445914440620563271648585751562500 := rfl
  have hBridge26 : ((q11EdgeS003G017082P03U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P03AtanArgument_exact : q11EdgeS003G017082P03U / q11EdgeS003G017082Y = q11EdgeS003G017082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P03U = N3.frac (2210870711007728900871) (1270484118927078301250) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122145614412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2210870711007728900871 : Int) * 1016387295141662641 * (122145614412500000000 : Int) = (736956903669242966957 : Int) * 1270484118927078301250 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P03U / q11EdgeS003G017082Y) = N3.frac (736956903669242966957) (122145614412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P03AtanArgument = N3.frac (736956903669242966957) (122145614412500000000) := rfl
  have hInt10 : (122145614412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122145614412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (736956903669242966957 : Int) * 122145614412500000000 = (736956903669242966957 : Int) * 122145614412500000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P03U / q11EdgeS003G017082Y) = q11EdgeS003G017082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P03LogK : Int := 2
def q11EdgeS003G017082P03LogDown : Rat := ((427629390593 : Rat) / 549755813888)
def q11EdgeS003G017082P03LogUp : Rat := ((855258781187 : Rat) / 1099511627776)
def q11EdgeS003G017082P03LogY : Rat := ((-122126423295 : Rat) / 977385204481)
theorem q11EdgeS003G017082P03LogK_exact : logRed q11EdgeS003G017082P03LogArgument = q11EdgeS003G017082P03LogK := by
  have hBridge1 : q11EdgeS003G017082P03LogArgument = N3.frac (5022225260873684871609298564470673744558641) (1614129896445914440620563271648585751562500) := rfl
  have hInt2 : (1614129896445914440620563271648585751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (350642721383822564017034635813525996244461 : Int) * 5022225260873684871609298564470673744558641 + (-1090994434061852544110514080626086674580311 : Int) * 1614129896445914440620563271648585751562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P03LogArgument.num = (5022225260873684871609298564470673744558641 : Int) ∧ q11EdgeS003G017082P03LogArgument.den = (1614129896445914440620563271648585751562500 : Nat) := N3.canonical hInt2 (350642721383822564017034635813525996244461) (-1090994434061852544110514080626086674580311) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5022225260873684871609298564470673744558641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5022225260873684871609298564470673744558641 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5022225260873684871609298564470673744558641 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1614129896445914440620563271648585751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1614129896445914440620563271648585751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1614129896445914440620563271648585751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3228259792891828881241126543297171503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5022225260873684871609298564470673744558641 : Int) * 1 * (3228259792891828881241126543297171503125000 : Int) = (5022225260873684871609298564470673744558641 : Int) * 1614129896445914440620563271648585751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P03LogArgument / pow2z (1 : Int)) = N3.frac (5022225260873684871609298564470673744558641) (3228259792891828881241126543297171503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3228259792891828881241126543297171503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3228259792891828881241126543297171503124999 rfl
  have hInt41 : (4 : Int) * 3228259792891828881241126543297171503125000 < (5022225260873684871609298564470673744558641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2153636611053739089863389520223335221175922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G017082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5022225260873684871609298564470673744558641 : Int) - (Nat.log2 1614129896445914440620563271648585751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G017082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G017082P03LogDown_exact : rdn (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK) = q11EdgeS003G017082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogArgument = N3.frac (5022225260873684871609298564470673744558641) (1614129896445914440620563271648585751562500) := rfl
  have hInt10 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5022225260873684871609298564470673744558641 : Int) * 1 * (6456519585783657762482253086594343006250000 : Int) = (5022225260873684871609298564470673744558641 : Int) * 1614129896445914440620563271648585751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK) = N3.frac (5022225260873684871609298564470673744558641) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6456519585783657762482253086594343006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (855258781186 : Int) * 6456519585783657762482253086594343006250000 ≤ (5022225260873684871609298564470673744558641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102786488885780522866253567298408183912416 rfl
  have hInt18 : (5022225260873684871609298564470673744558641 : Int) * 1099511627776 < ((855258781186 : Int)+1) * 6456519585783657762482253086594343006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6353733096897877239615999519295934822337583 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK)) = N3.frac (855258781186) 1099511627776 := root129_rdn_cert (855258781186 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P03LogDown = N3.frac (427629390593) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (855258781186 : Int) * 549755813888 = (427629390593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK)) = q11EdgeS003G017082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P03LogUp_exact : rup (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK) = q11EdgeS003G017082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogArgument = N3.frac (5022225260873684871609298564470673744558641) (1614129896445914440620563271648585751562500) := rfl
  have hInt10 : (1614129896445914440620563271648585751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5022225260873684871609298564470673744558641 : Int) * 1 * (6456519585783657762482253086594343006250000 : Int) = (5022225260873684871609298564470673744558641 : Int) * 1614129896445914440620563271648585751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK) = N3.frac (5022225260873684871609298564470673744558641) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6456519585783657762482253086594343006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((855258781187 : Int)-1) * 6456519585783657762482253086594343006250000 < (5022225260873684871609298564470673744558641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102786488885780522866253567298408183912415 rfl
  have hInt18 : (5022225260873684871609298564470673744558641 : Int) * 1099511627776 ≤ (855258781187 : Int) * 6456519585783657762482253086594343006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6353733096897877239615999519295934822337584 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK)) = N3.frac (855258781187) 1099511627776 := root129_rup_cert (855258781187 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P03LogUp = N3.frac (855258781187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (855258781187 : Int) * 1099511627776 = (855258781187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P03LogArgument / pow2z q11EdgeS003G017082P03LogK)) = q11EdgeS003G017082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P03LogY_exact : logCoordinate q11EdgeS003G017082P03LogDown = q11EdgeS003G017082P03LogY := by
  have hBridge1 : q11EdgeS003G017082P03LogDown = N3.frac (427629390593) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((427629390593 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-122126423295 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P03LogDown - (1 : Rat)) = N3.frac (-122126423295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((427629390593 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (977385204481 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P03LogDown + (1 : Rat)) = N3.frac (977385204481) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-122126423295 : Int) * 549755813888 * (977385204481 : Int) = (-122126423295 : Int) * 549755813888 * (977385204481 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P03LogDown - (1 : Rat)) / (q11EdgeS003G017082P03LogDown + (1 : Rat))) = N3.frac (-122126423295) (977385204481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P03LogDown = ((q11EdgeS003G017082P03LogDown - (1 : Rat)) / (q11EdgeS003G017082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P03LogDown = N3.frac (-122126423295) (977385204481) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt23 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-122126423295 : Int) * 977385204481 = (-122126423295 : Int) * 977385204481 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P03LogDown = q11EdgeS003G017082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P03LogH0 : Rat := ((8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236 : Rat) / 8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811)
def q11EdgeS003G017082P03LogH1 : Rat := ((9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891 : Rat) / 27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353)
def q11EdgeS003G017082P03LogH2 : Rat := ((9697564460819992461060753373873318901194574189514434727352854073632710816 : Rat) / 47946537778373779283029024136425760360018917701823422681255093970302758455)
def q11EdgeS003G017082P03LogH3 : Rat := ((1451664734815218782020796319383429650254905950033 : Rat) / 10038197288843932021392188211285237696661100651531)
def q11EdgeS003G017082P03LogH4 : Rat := ((10642333986723493675186196 : Rat) / 94572901955898252065456739)
def q11EdgeS003G017082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P03LogP1 : Rat := ((14914863266829518657025 : Rat) / 955281837938366182479361)
def q11EdgeS003G017082P03LogP2 : Rat := ((222453146268220501448935751889652559581850625 : Rat) / 912563389894902911035653473753203426969190968321)
def q11EdgeS003G017082P03LogP3 : Rat := ((3317858259866535975392231781451562297933233404329831776014156890625 : Rat) / 871755232334068714236891347935013824727616685487698594204638072187322881)
def q11EdgeS003G017082P03LogP4 : Rat := ((49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625 : Rat) / 832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041)
def q11EdgeS003G017082P03LogP5 : Rat := ((738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625 : Rat) / 795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801)
def q11EdgeS003G017082P03LogP6 : Rat := ((11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625 : Rat) / 759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161)
theorem q11EdgeS003G017082P03LogH6_exact : hsum (q11EdgeS003G017082P03LogY ^ 2) 6 0 = q11EdgeS003G017082P03LogH6 := by
  have hBridge1 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt2 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge6 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge8 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P03LogH5_exact : hsum (q11EdgeS003G017082P03LogY ^ 2) 5 1 = q11EdgeS003G017082P03LogH5 := by
  have hBridge1 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt2 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge6 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge8 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14914863266829518657025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 955281837938366182479361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH6)) = q11EdgeS003G017082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 5 0 q11EdgeS003G017082P03LogH6 q11EdgeS003G017082P03LogH5 q11EdgeS003G017082P03LogH6_exact hBridge32
theorem q11EdgeS003G017082P03LogH4_exact : hsum (q11EdgeS003G017082P03LogY ^ 2) 4 2 = q11EdgeS003G017082P03LogH4 := by
  have hBridge1 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt2 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge6 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge8 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogH4 = N3.frac (10642333986723493675186196) (94572901955898252065456739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10508100217322028007272971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14914863266829518657025 : Int) * (1 : Int) * (10508100217322028007272971 : Int) = (14914863266829518657025 : Int) * 955281837938366182479361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH5) = N3.frac (14914863266829518657025) (10508100217322028007272971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10508100217322028007272971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94572901955898252065456739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10508100217322028007272971 + (14914863266829518657025 : Int) * 9) * (94572901955898252065456739 : Int) = (10642333986723493675186196 : Int) * 9 * 10508100217322028007272971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH5)) = N3.frac (10642333986723493675186196) (94572901955898252065456739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94572901955898252065456739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94572901955898252065456739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10642333986723493675186196 : Int) * 94572901955898252065456739 = (10642333986723493675186196 : Int) * 94572901955898252065456739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH5)) = q11EdgeS003G017082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 4 1 q11EdgeS003G017082P03LogH5 q11EdgeS003G017082P03LogH4 q11EdgeS003G017082P03LogH5_exact hBridge32
theorem q11EdgeS003G017082P03LogH3_exact : hsum (q11EdgeS003G017082P03LogY ^ 2) 3 3 = q11EdgeS003G017082P03LogH3 := by
  have hBridge1 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt2 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge6 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge8 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogH3 = N3.frac (1451664734815218782020796319383429650254905950033) (10038197288843932021392188211285237696661100651531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P03LogH4 = N3.frac (10642333986723493675186196) (94572901955898252065456739) := rfl
  have hInt19 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94572901955898252065456739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10038197288843932021392188211285237696661100651531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14914863266829518657025 : Int) * (10642333986723493675186196 : Int) * (10038197288843932021392188211285237696661100651531 : Int) = (17636550694657064679055146342681407874748714100 : Int) * 955281837938366182479361 * 94572901955898252065456739 := rfl
  have hBridge23 : ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH4) = N3.frac (17636550694657064679055146342681407874748714100) (10038197288843932021392188211285237696661100651531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10038197288843932021392188211285237696661100651531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10038197288843932021392188211285237696661100651531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10038197288843932021392188211285237696661100651531 + (17636550694657064679055146342681407874748714100 : Int) * 7) * (10038197288843932021392188211285237696661100651531 : Int) = (1451664734815218782020796319383429650254905950033 : Int) * 7 * 10038197288843932021392188211285237696661100651531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH4)) = N3.frac (1451664734815218782020796319383429650254905950033) (10038197288843932021392188211285237696661100651531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10038197288843932021392188211285237696661100651531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10038197288843932021392188211285237696661100651531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1451664734815218782020796319383429650254905950033 : Int) * 10038197288843932021392188211285237696661100651531 = (1451664734815218782020796319383429650254905950033 : Int) * 10038197288843932021392188211285237696661100651531 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH4)) = q11EdgeS003G017082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 3 2 q11EdgeS003G017082P03LogH4 q11EdgeS003G017082P03LogH3 q11EdgeS003G017082P03LogH4_exact hBridge32
theorem q11EdgeS003G017082P03LogH2_exact : hsum (q11EdgeS003G017082P03LogY ^ 2) 2 4 = q11EdgeS003G017082P03LogH2 := by
  have hBridge1 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt2 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge6 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge8 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogH2 = N3.frac (9697564460819992461060753373873318901194574189514434727352854073632710816) (47946537778373779283029024136425760360018917701823422681255093970302758455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P03LogH3 = N3.frac (1451664734815218782020796319383429650254905950033) (10038197288843932021392188211285237696661100651531) := rfl
  have hInt19 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10038197288843932021392188211285237696661100651531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9589307555674755856605804827285152072003783540364684536251018794060551691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14914863266829518657025 : Int) * (1451664734815218782020796319383429650254905950033 : Int) * (9589307555674755856605804827285152072003783540364684536251018794060551691 : Int) = (21651381029047320890989709317633365838158129829950038220367055914431825 : Int) * 955281837938366182479361 * 10038197288843932021392188211285237696661100651531 := rfl
  have hBridge23 : ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH3) = N3.frac (21651381029047320890989709317633365838158129829950038220367055914431825) (9589307555674755856605804827285152072003783540364684536251018794060551691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9589307555674755856605804827285152072003783540364684536251018794060551691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47946537778373779283029024136425760360018917701823422681255093970302758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9589307555674755856605804827285152072003783540364684536251018794060551691 + (21651381029047320890989709317633365838158129829950038220367055914431825 : Int) * 5) * (47946537778373779283029024136425760360018917701823422681255093970302758455 : Int) = (9697564460819992461060753373873318901194574189514434727352854073632710816 : Int) * 5 * 9589307555674755856605804827285152072003783540364684536251018794060551691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH3)) = N3.frac (9697564460819992461060753373873318901194574189514434727352854073632710816) (47946537778373779283029024136425760360018917701823422681255093970302758455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47946537778373779283029024136425760360018917701823422681255093970302758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47946537778373779283029024136425760360018917701823422681255093970302758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9697564460819992461060753373873318901194574189514434727352854073632710816 : Int) * 47946537778373779283029024136425760360018917701823422681255093970302758455 = (9697564460819992461060753373873318901194574189514434727352854073632710816 : Int) * 47946537778373779283029024136425760360018917701823422681255093970302758455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH3)) = q11EdgeS003G017082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 2 3 q11EdgeS003G017082P03LogH3 q11EdgeS003G017082P03LogH2 q11EdgeS003G017082P03LogH3_exact hBridge32
theorem q11EdgeS003G017082P03LogH1_exact : hsum (q11EdgeS003G017082P03LogY ^ 2) 1 5 = q11EdgeS003G017082P03LogH1 := by
  have hBridge1 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt2 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge6 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge8 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogH1 = N3.frac (9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891) (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P03LogH2 = N3.frac (9697564460819992461060753373873318901194574189514434727352854073632710816) (47946537778373779283029024136425760360018917701823422681255093970302758455) := rfl
  have hInt19 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47946537778373779283029024136425760360018917701823422681255093970302758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9160491346341242472863914966413562991163283394297756726429623924320753151986605154236973881149451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14914863266829518657025 : Int) * (9697564460819992461060753373873318901194574189514434727352854073632710816 : Int) * (9160491346341242472863914966413562991163283394297756726429623924320753151986605154236973881149451 : Int) = (28927569590879102488764946853367693792512114263019807348330510074993747854003978359039702376480 : Int) * 955281837938366182479361 * 47946537778373779283029024136425760360018917701823422681255093970302758455 := rfl
  have hBridge23 : ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH2) = N3.frac (28927569590879102488764946853367693792512114263019807348330510074993747854003978359039702376480) (9160491346341242472863914966413562991163283394297756726429623924320753151986605154236973881149451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9160491346341242472863914966413562991163283394297756726429623924320753151986605154236973881149451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9160491346341242472863914966413562991163283394297756726429623924320753151986605154236973881149451 + (28927569590879102488764946853367693792512114263019807348330510074993747854003978359039702376480 : Int) * 3) * (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 : Int) = (9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891 : Int) * 3 * 9160491346341242472863914966413562991163283394297756726429623924320753151986605154236973881149451 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH2)) = N3.frac (9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891) (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891 : Int) * 27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 = (9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891 : Int) * 27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH2)) = q11EdgeS003G017082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 1 4 q11EdgeS003G017082P03LogH2 q11EdgeS003G017082P03LogH1 q11EdgeS003G017082P03LogH2_exact hBridge32
theorem q11EdgeS003G017082P03LogH0_exact : hsum (q11EdgeS003G017082P03LogY ^ 2) 0 6 = q11EdgeS003G017082P03LogH0 := by
  have hBridge1 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt2 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge6 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge8 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P03LogH0 = N3.frac (8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236) (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P03LogH1 = N3.frac (9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891) (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353) := rfl
  have hInt19 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14914863266829518657025 : Int) * (9247274055113879780330209806973666072540819737086816148474615454545734395548617089314092988278891 : Int) * (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) = (45973942707641217112575795662973766794935614514079599681193504431265270889106290156582815211004263611053693576158786425 : Int) * 955281837938366182479361 * 27481474039023727418591744899240688973489850182893270179288871772962259455959815462710921643448353 := rfl
  have hBridge23 : ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH1) = N3.frac (45973942707641217112575795662973766794935614514079599681193504431265270889106290156582815211004263611053693576158786425) (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 + (45973942707641217112575795662973766794935614514079599681193504431265270889106290156582815211004263611053693576158786425 : Int) * 1) * (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) = (8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236 : Int) * 1 * 8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH1)) = N3.frac (8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236) (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236 : Int) * 8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 = (8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236 : Int) * 8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P03LogY ^ 2) * q11EdgeS003G017082P03LogH1)) = q11EdgeS003G017082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 0 5 q11EdgeS003G017082P03LogH1 q11EdgeS003G017082P03LogH0 q11EdgeS003G017082P03LogH1_exact hBridge32
theorem q11EdgeS003G017082P03LogP0_exact : (q11EdgeS003G017082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P03LogP0 := by
  have hBridge1 : q11EdgeS003G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P03LogP1_exact : (q11EdgeS003G017082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P03LogP1 := by
  have hBridge1 : q11EdgeS003G017082P03LogP1 = N3.frac (14914863266829518657025) (955281837938366182479361) := rfl
  have hBridge2 : q11EdgeS003G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt4 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge8 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge10 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14914863266829518657025 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 1 * 955281837938366182479361 := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogP0 * (q11EdgeS003G017082P03LogY ^ 2)) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14914863266829518657025 : Int) * 955281837938366182479361 = (14914863266829518657025 : Int) * 955281837938366182479361 := rfl
  have hBridge19 : (q11EdgeS003G017082P03LogP0 * (q11EdgeS003G017082P03LogY ^ 2)) = q11EdgeS003G017082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 0 q11EdgeS003G017082P03LogP0 q11EdgeS003G017082P03LogP1 q11EdgeS003G017082P03LogP0_exact hBridge19
theorem q11EdgeS003G017082P03LogP2_exact : (q11EdgeS003G017082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P03LogP2 := by
  have hBridge1 : q11EdgeS003G017082P03LogP2 = N3.frac (222453146268220501448935751889652559581850625) (912563389894902911035653473753203426969190968321) := rfl
  have hBridge2 : q11EdgeS003G017082P03LogP1 = N3.frac (14914863266829518657025) (955281837938366182479361) := rfl
  have hBridge3 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt4 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge8 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge10 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge9.trans hBridge8
  have hInt11 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (912563389894902911035653473753203426969190968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14914863266829518657025 : Int) * (14914863266829518657025 : Int) * (912563389894902911035653473753203426969190968321 : Int) = (222453146268220501448935751889652559581850625 : Int) * 955281837938366182479361 * 955281837938366182479361 := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogP1 * (q11EdgeS003G017082P03LogY ^ 2)) = N3.frac (222453146268220501448935751889652559581850625) (912563389894902911035653473753203426969190968321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (912563389894902911035653473753203426969190968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (912563389894902911035653473753203426969190968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222453146268220501448935751889652559581850625 : Int) * 912563389894902911035653473753203426969190968321 = (222453146268220501448935751889652559581850625 : Int) * 912563389894902911035653473753203426969190968321 := rfl
  have hBridge19 : (q11EdgeS003G017082P03LogP1 * (q11EdgeS003G017082P03LogY ^ 2)) = q11EdgeS003G017082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 1 q11EdgeS003G017082P03LogP1 q11EdgeS003G017082P03LogP2 q11EdgeS003G017082P03LogP1_exact hBridge19
theorem q11EdgeS003G017082P03LogP3_exact : (q11EdgeS003G017082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P03LogP3 := by
  have hBridge1 : q11EdgeS003G017082P03LogP3 = N3.frac (3317858259866535975392231781451562297933233404329831776014156890625) (871755232334068714236891347935013824727616685487698594204638072187322881) := rfl
  have hBridge2 : q11EdgeS003G017082P03LogP2 = N3.frac (222453146268220501448935751889652559581850625) (912563389894902911035653473753203426969190968321) := rfl
  have hBridge3 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt4 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge8 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge10 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge9.trans hBridge8
  have hInt11 : (912563389894902911035653473753203426969190968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (871755232334068714236891347935013824727616685487698594204638072187322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222453146268220501448935751889652559581850625 : Int) * (14914863266829518657025 : Int) * (871755232334068714236891347935013824727616685487698594204638072187322881 : Int) = (3317858259866535975392231781451562297933233404329831776014156890625 : Int) * 912563389894902911035653473753203426969190968321 * 955281837938366182479361 := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogP2 * (q11EdgeS003G017082P03LogY ^ 2)) = N3.frac (3317858259866535975392231781451562297933233404329831776014156890625) (871755232334068714236891347935013824727616685487698594204638072187322881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (871755232334068714236891347935013824727616685487698594204638072187322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (871755232334068714236891347935013824727616685487698594204638072187322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3317858259866535975392231781451562297933233404329831776014156890625 : Int) * 871755232334068714236891347935013824727616685487698594204638072187322881 = (3317858259866535975392231781451562297933233404329831776014156890625 : Int) * 871755232334068714236891347935013824727616685487698594204638072187322881 := rfl
  have hBridge19 : (q11EdgeS003G017082P03LogP2 * (q11EdgeS003G017082P03LogY ^ 2)) = q11EdgeS003G017082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 2 q11EdgeS003G017082P03LogP2 q11EdgeS003G017082P03LogP3 q11EdgeS003G017082P03LogP2_exact hBridge19
theorem q11EdgeS003G017082P03LogP4_exact : (q11EdgeS003G017082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P03LogP4 := by
  have hBridge1 : q11EdgeS003G017082P03LogP4 = N3.frac (49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625) (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041) := rfl
  have hBridge2 : q11EdgeS003G017082P03LogP3 = N3.frac (3317858259866535975392231781451562297933233404329831776014156890625) (871755232334068714236891347935013824727616685487698594204638072187322881) := rfl
  have hBridge3 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt4 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge8 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge10 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge9.trans hBridge8
  have hInt11 : (871755232334068714236891347935013824727616685487698594204638072187322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3317858259866535975392231781451562297933233404329831776014156890625 : Int) * (14914863266829518657025 : Int) * (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 : Int) = (49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625 : Int) * 871755232334068714236891347935013824727616685487698594204638072187322881 * 955281837938366182479361 := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogP3 * (q11EdgeS003G017082P03LogY ^ 2)) = N3.frac (49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625) (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625 : Int) * 832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 = (49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625 : Int) * 832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 := rfl
  have hBridge19 : (q11EdgeS003G017082P03LogP3 * (q11EdgeS003G017082P03LogY ^ 2)) = q11EdgeS003G017082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 3 q11EdgeS003G017082P03LogP3 q11EdgeS003G017082P03LogP4 q11EdgeS003G017082P03LogP3_exact hBridge19
theorem q11EdgeS003G017082P03LogP5_exact : (q11EdgeS003G017082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P03LogP5 := by
  have hBridge1 : q11EdgeS003G017082P03LogP5 = N3.frac (738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625) (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801) := rfl
  have hBridge2 : q11EdgeS003G017082P03LogP4 = N3.frac (49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625) (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041) := rfl
  have hBridge3 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt4 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge8 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge10 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge9.trans hBridge8
  have hInt11 : (832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49485402284630304809968870116975859230722153885312832010708639378927026312548899812890625 : Int) * (14914863266829518657025 : Int) * (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 : Int) = (738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625 : Int) * 832771940576476588442174087855778453742116672208886975129965811301886650180600468566997625559041 * 955281837938366182479361 := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogP4 * (q11EdgeS003G017082P03LogY ^ 2)) = N3.frac (738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625) (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625 : Int) * 795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 = (738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625 : Int) * 795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 := rfl
  have hBridge19 : (q11EdgeS003G017082P03LogP4 * (q11EdgeS003G017082P03LogY ^ 2)) = q11EdgeS003G017082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 4 q11EdgeS003G017082P03LogP4 q11EdgeS003G017082P03LogP5 q11EdgeS003G017082P03LogP4_exact hBridge19
theorem q11EdgeS003G017082P03LogP6_exact : (q11EdgeS003G017082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P03LogP6 := by
  have hBridge1 : q11EdgeS003G017082P03LogP6 = N3.frac (11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625) (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161) := rfl
  have hBridge2 : q11EdgeS003G017082P03LogP5 = N3.frac (738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625) (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801) := rfl
  have hBridge3 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hInt4 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge8 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge10 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge9.trans hBridge8
  have hInt11 : (795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (738068008779314074046076208755790140820575341039865625786807290383122220199823597600259057365711555033212890625 : Int) * (14914863266829518657025 : Int) * (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 : Int) = (11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625 : Int) * 795531909977396421149210636436216052868577146100519846991000621396620882177459763973965607992526232749964467537069452801 * 955281837938366182479361 := rfl
  have hBridge15 : (q11EdgeS003G017082P03LogP5 * (q11EdgeS003G017082P03LogY ^ 2)) = N3.frac (11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625) (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625 : Int) * 759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 = (11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625 : Int) * 759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 := rfl
  have hBridge19 : (q11EdgeS003G017082P03LogP5 * (q11EdgeS003G017082P03LogY ^ 2)) = q11EdgeS003G017082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03LogY ^ 2) 5 q11EdgeS003G017082P03LogP5 q11EdgeS003G017082P03LogP6 q11EdgeS003G017082P03LogP5_exact hBridge19
def q11EdgeS003G017082P03LogPositive : QI := ⟨((1248030433435 : Rat) / 1099511627776), ((1248030433445 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P03LogPositive_exact : logPos q11EdgeS003G017082P03LogArgument q11EdgeS003G017082P03LogK = q11EdgeS003G017082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P03LogArgument q11EdgeS003G017082P03LogK q11EdgeS003G017082P03LogDown q11EdgeS003G017082P03LogUp q11EdgeS003G017082P03LogY q11EdgeS003G017082P03LogH0 q11EdgeS003G017082P03LogP6 q11EdgeS003G017082P03LogPositive
    q11EdgeS003G017082P03LogDown_exact q11EdgeS003G017082P03LogUp_exact q11EdgeS003G017082P03LogY_exact q11EdgeS003G017082P03LogH0_exact q11EdgeS003G017082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P03LogDown = N3.frac (427629390593) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082P03LogUp = N3.frac (855258781187) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P03LogY = N3.frac (-122126423295) (977385204481) := rfl
  have hBridge7 : q11EdgeS003G017082P03LogH0 = N3.frac (8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236) (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811) := rfl
  have hBridge8 : q11EdgeS003G017082P03LogP6 = N3.frac (11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625) (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (427629390593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427629390592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (977385204481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977385204480 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-122126423295 : Int) * 1 < (0 : Int) * 977385204481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122126423294 rfl
  have hBridge16 : q11EdgeS003G017082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082P03LogY) = N3.frac (122126423295) (977385204481) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-122126423295) (977385204481))
  have hInt18 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-122126423295 : Int) * (8796824952459001849753892796461350348349284221619797916582200339794094974841163693870204503128792823860662836483922767236 : Int) * (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 : Int) = (-1074324767796026311036231903234690150749800389359804030912876898360186476038884332667978391937322104309165685667710921333551493162620 : Int) * 977385204481 * 8750851009751360632641317000798376581554348607105718316901006835362829703952057403713621687917788560249609142907763980811 := rfl
  have hBridge22 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0) = N3.frac (-1074324767796026311036231903234690150749800389359804030912876898360186476038884332667978391937322104309165685667710921333551493162620) (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1074324767796026311036231903234690150749800389359804030912876898360186476038884332667978391937322104309165685667710921333551493162620 : Int) * (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 : Int) = (-2148649535592052622072463806469380301499600778719608061825753796720372952077768665335956783874644208618331371335421842667102986325240 : Int) * 1 * 8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) = N3.frac (-2148649535592052622072463806469380301499600778719608061825753796720372952077768665335956783874644208618331371335421842667102986325240) (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742770908757553492111731600261633142632574292082953480715873405732590258029969170220856317887587680464741489639133653386829275626924713652748542555471261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122126423295 : Int) * (11008183432564598167102358557711664480787672834867133352010975103645358260927798897354663564610908906174701835755163417552168212890625 : Int) * (742770908757553492111731600261633142632574292082953480715873405732590258029969170220856317887587680464741489639133653386829275626924713652748542555471261441 : Int) = (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375 : Int) * 977385204481 * 759957185101826123078647745787651167378132399653219833766457002443966237752072017106276634058262886781655271606871457964002598453740725746140161 := rfl
  have hBridge32 : ((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) = N3.frac (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375) (742770908757553492111731600261633142632574292082953480715873405732590258029969170220856317887587680464741489639133653386829275626924713652748542555471261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (977385204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-122126423295 : Int) * (-122126423295 : Int) * (955281837938366182479361 : Int) = (14914863266829518657025 : Int) * 977385204481 * 977385204481 := rfl
  have hBridge37 : (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) = N3.frac (14914863266829518657025) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082P03LogY ^ 2) = (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogY) := pow_two q11EdgeS003G017082P03LogY
  have hBridge39 : (q11EdgeS003G017082P03LogY ^ 2) = N3.frac (14914863266829518657025) (955281837938366182479361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 955281837938366182479361 - (14914863266829518657025 : Int) * 1) * (955281837938366182479361 : Int) = (940366974671536663822336 : Int) * 1 * 955281837938366182479361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2)) = N3.frac (940366974671536663822336) (955281837938366182479361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (742770908757553492111731600261633142632574292082953480715873405732590258029969170220856317887587680464741489639133653386829275626924713652748542555471261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (955281837938366182479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (731173989290722409090076472666027459107409523289440347355508848469855516058597035072952572236298806036739583669270842331448292988333331336488526015591612416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (940366974671536663822336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375 : Int) * 955281837938366182479361 * (731173989290722409090076472666027459107409523289440347355508848469855516058597035072952572236298806036739583669270842331448292988333331336488526015591612416 : Int) = (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375 : Int) * 742770908757553492111731600261633142632574292082953480715873405732590258029969170220856317887587680464741489639133653386829275626924713652748542555471261441 * (940366974671536663822336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))) = N3.frac (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375) (731173989290722409090076472666027459107409523289440347355508848469855516058597035072952572236298806036739583669270842331448292988333331336488526015591612416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (731173989290722409090076472666027459107409523289440347355508848469855516058597035072952572236298806036739583669270842331448292988333331336488526015591612416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375 : Int) * (365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 : Int) = (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375 : Int) * 1 * 731173989290722409090076472666027459107409523289440347355508848469855516058597035072952572236298806036739583669270842331448292988333331336488526015591612416 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2)))) = N3.frac (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375) (365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G017082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G017082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G017082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((855258781187 : Int) * 549755813888 - (427629390593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G017082P03LogUp - q11EdgeS003G017082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (855258781186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (427629390593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (855258781186 : Int) = (1 : Int) * 1099511627776 * (427629390593 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082P03LogUp - q11EdgeS003G017082P03LogDown) / q11EdgeS003G017082P03LogDown) = N3.frac (1) (855258781186) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2148649535592052622072463806469380301499600778719608061825753796720372952077768665335956783874644208618331371335421842667102986325240 : Int) * 365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 - (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375 : Int) * 8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091) * (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) = (-1010259531721838672526511797265909087425778715950527383980454382574380072602698996239696263789514336639646406165617191269519789737398691381758317405594483445 : Int) * 8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 * 365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) = N3.frac (-1010259531721838672526511797265909087425778715950527383980454382574380072602698996239696263789514336639646406165617191269519789737398691381758317405594483445) (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1010259531721838672526511797265909087425778715950527383980454382574380072602698996239696263789514336639646406165617191269519789737398691381758317405594483445 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288) * (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 : Int) = (2176601194958740257317840407778891964678109821028793174627385503512865167336776496340337859772904446761246187797837861087029532391880961537855830790947937380607104809979271 : Int) * 4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) + ((q11EdgeS003G017082P03LogK : Rat) * L2.lo)) = N3.frac (2176601194958740257317840407778891964678109821028793174627385503512865167336776496340337859772904446761246187797837861087029532391880961537855830790947937380607104809979271) (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2148649535592052622072463806469380301499600778719608061825753796720372952077768665335956783874644208618331371335421842667102986325240 : Int) * 365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 + (1344390069594390203187123784811960422939691727648956162830904584993499520535993427570969898233985443050177075613848653513874927912524144287109375 : Int) * 8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091) * (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) = (-1010259531692262090995435212795792364159915586645854165972177346992100171732842006787904408382952998878498726418513295606015119360093442967682786231278077195 : Int) * 8552952303548598936902107139954462935415338786170780026748677724015878012023962319349288102210604139076886820541232049307445795214091 * 365586994645361204545038236333013729553704761644720173677754424234927758029298517536476286118149403018369791834635421165724146494166665668244263007795806208 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) = N3.frac (-1010259531692262090995435212795792364159915586645854165972177346992100171732842006787904408382952998878498726418513295606015119360093442967682786231278077195) (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (855258781186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1010259531692262090995435212795792364159915586645854165972177346992100171732842006787904408382952998878498726418513295606015119360093442967682786231278077195 : Int) * 855258781186 + (1 : Int) * 4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288) * (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) = (-1010259531687560055740652608356673654691807744951536976818466775819531138000247842327569251527920486827314540808050900146979213738164157957796420258366981387 : Int) * 4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 * 855258781186 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) + ((q11EdgeS003G017082P03LogUp - q11EdgeS003G017082P03LogDown) / q11EdgeS003G017082P03LogDown)) = N3.frac (-1010259531687560055740652608356673654691807744951536976818466775819531138000247842327569251527920486827314540808050900146979213738164157957796420258366981387) (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1010259531687560055740652608356673654691807744951536976818466775819531138000247842327569251527920486827314540808050900146979213738164157957796420258366981387 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288) * (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 : Int) = (2176601194975085575536978602240444288607878293794866739734811723219892973820694567727292845838882695928752569620502874395051417033335902662584905445574387300642168451609209 : Int) * 4021456941098973249995420599663151025090752378091921910455298666584205338322283692901239147299643433202067710180989632822965611435833322350686893085753868288 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) + ((q11EdgeS003G017082P03LogUp - q11EdgeS003G017082P03LogDown) / q11EdgeS003G017082P03LogDown)) + ((q11EdgeS003G017082P03LogK : Rat) * L2.hi)) = N3.frac (2176601194975085575536978602240444288607878293794866739734811723219892973820694567727292845838882695928752569620502874395051417033335902662584905445574387300642168451609209) (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1248030433435 : Int) * 1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 ≤ (2176601194958740257317840407778891964678109821028793174627385503512865167336776496340337859772904446761246187797837861087029532391880961537855830790947937380607104809979271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 878775900174949178544760952463713467729246515955404973208372127959604340864800189061439847659088961091700491527110467390664222742068965907929953004395464730947426027831296 rfl
  have hInt115 : (2176601194958740257317840407778891964678109821028793174627385503512865167336776496340337859772904446761246187797837861087029532391880961537855830790947937380607104809979271 : Int) * 1099511627776 < ((1248030433435 : Int)+1) * 1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1038804199454917063861807860699639033706392092067247610130984612316830241999142764478045677138180589804976387488330298382615735713890984706373108044948535269052573972168703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) + ((q11EdgeS003G017082P03LogK : Rat) * L2.lo))) = N3.frac (1248030433435) 1099511627776 := root129_rdn_cert (1248030433435 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1248030433445 : Int)-1) * 1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 < (2176601194975085575536978602240444288607878293794866739734811723219892973820694567727292845838882695928752569620502874395051417033335902662584905445574387300642168451609209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1592422445147498665200665165808911548639569883181250859050514799499178931982760308649213400459121767728195133055988436188561041647538530881755364362197324335234874221789183 rfl
  have hInt119 : (2176601194975085575536978602240444288607878293794866739734811723219892973820694567727292845838882695928752569620502874395051417033335902662584905445574387300642168451609209 : Int) * 1099511627776 ≤ (1248030433445 : Int) * 1917580099629866242406568813163352501435638608022652583339356740276434582863942953539485524797269550896676879015440765773279958455959950614303061049344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325157654482367577205903647354440952796068724841401724288841940777255650881182644890272124338147783168481745959452329584718916808421419732547696687146675664765125778210816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) + ((q11EdgeS003G017082P03LogUp - q11EdgeS003G017082P03LogDown) / q11EdgeS003G017082P03LogDown)) + ((q11EdgeS003G017082P03LogK : Rat) * L2.hi))) = N3.frac (1248030433445) 1099511627776 := root129_rup_cert (1248030433445 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082P03LogPositive.lo = N3.frac (1248030433435) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G017082P03LogPositive.hi = N3.frac (1248030433445) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1248030433435 : Int) * 1099511627776 = (1248030433435 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) + ((q11EdgeS003G017082P03LogK : Rat) * L2.lo))) = q11EdgeS003G017082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1248030433445 : Int) * 1099511627776 = (1248030433445 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082P03LogY * q11EdgeS003G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P03LogY) * q11EdgeS003G017082P03LogP6) / ((1 : Rat) - (q11EdgeS003G017082P03LogY ^ 2))))) + ((q11EdgeS003G017082P03LogUp - q11EdgeS003G017082P03LogDown) / q11EdgeS003G017082P03LogDown)) + ((q11EdgeS003G017082P03LogK : Rat) * L2.hi))) = q11EdgeS003G017082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082P03LogValue : QI := ⟨((1248030433435 : Rat) / 1099511627776), ((1248030433445 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P03LogValue_exact : logI q11EdgeS003G017082P03LogArgument = q11EdgeS003G017082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P03LogArgument q11EdgeS003G017082P03LogK q11EdgeS003G017082P03LogPositive q11EdgeS003G017082P03LogValue q11EdgeS003G017082P03LogK_exact q11EdgeS003G017082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P03LogArgument = N3.frac (5022225260873684871609298564470673744558641) (1614129896445914440620563271648585751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1614129896445914440620563271648585751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1614129896445914440620563271648585751562499 rfl
  have hInt7 : (0 : Int) * 1614129896445914440620563271648585751562500 < (5022225260873684871609298564470673744558641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5022225260873684871609298564470673744558640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P03LogPositive.lo = N3.frac (1248030433435) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G017082P03LogPositive.hi = N3.frac (1248030433445) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G017082P03LogValue.lo = N3.frac (1248030433435) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G017082P03LogValue.hi = N3.frac (1248030433445) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1248030433435 : Int) * 1099511627776 = (1248030433435 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G017082P03LogPositive.lo = q11EdgeS003G017082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1248030433445 : Int) * 1099511627776 = (1248030433445 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G017082P03LogPositive.hi = q11EdgeS003G017082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P03AtanMagnitude : Rat := ((736956903669242966957 : Rat) / 122145614412500000000)
def q11EdgeS003G017082P03AtanReduced : Rat := ((122145614412500000000 : Rat) / 736956903669242966957)
def q11EdgeS003G017082P03AtanRatio : Rat := ((-248374446019242966957 : Rat) / 3069973229089471867828)
def q11EdgeS003G017082P03AtanDown : Rat := ((-11119420719 : Rat) / 137438953472)
def q11EdgeS003G017082P03AtanUp : Rat := ((-88955365751 : Rat) / 1099511627776)
def q11EdgeS003G017082P03AtanIndex : Nat := 1
theorem q11EdgeS003G017082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P03AtanArgument = q11EdgeS003G017082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P03AtanArgument = N3.frac (736956903669242966957) (122145614412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122145614412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122145614412499999999 rfl
  have hInt5 : (0 : Int) * 122145614412500000000 ≤ (736956903669242966957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736956903669242966957 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P03AtanMagnitude = N3.frac (736956903669242966957) (122145614412500000000) := rfl
  have hInt8 : (122145614412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122145614412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (736956903669242966957 : Int) * 122145614412500000000 = (736956903669242966957 : Int) * 122145614412500000000 := rfl
  have hBridge11 : q11EdgeS003G017082P03AtanArgument = q11EdgeS003G017082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P03AtanMagnitude = q11EdgeS003G017082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P03AtanMagnitude = N3.frac (736956903669242966957) (122145614412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122145614412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122145614412499999999 rfl
  have hInt5 : (1 : Int) * 122145614412500000000 < (736956903669242966957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614811289256742966956 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122145614412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122145614412500000000 * (736956903669242966957 : Int) = (122145614412500000000 : Int) * 1 * (736956903669242966957 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P03AtanMagnitude) = N3.frac (122145614412500000000) (736956903669242966957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P03AtanReduced = N3.frac (122145614412500000000) (736956903669242966957) := rfl
  have hInt14 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122145614412500000000 : Int) * 736956903669242966957 = (122145614412500000000 : Int) * 736956903669242966957 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P03AtanMagnitude) = q11EdgeS003G017082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P03AtanIndex_exact : atIdx q11EdgeS003G017082P03AtanReduced = q11EdgeS003G017082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P03AtanReduced = N3.frac (122145614412500000000) (736956903669242966957) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (736956903669242966957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736956903669242966956 rfl
  have hInt12 : (1 : Int) * 736956903669242966957 ≤ (122145614412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240208011630757033043 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (736956903669242966957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736956903669242966956 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (122145614412500000000 : Int) * 8 < (3 : Int) * 736956903669242966957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1233705795707728900870 rfl
  have hBridge25 : q11EdgeS003G017082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P03AtanIndex]
theorem q11EdgeS003G017082P03AtanRatio_exact : (q11EdgeS003G017082P03AtanReduced - (q11EdgeS003G017082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P03AtanReduced * ((q11EdgeS003G017082P03AtanIndex : Rat) / 4)) = q11EdgeS003G017082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P03AtanReduced = N3.frac (122145614412500000000) (736956903669242966957) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2947827614676971867828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122145614412500000000 : Int) * 4 - (1 : Int) * 736956903669242966957) * (2947827614676971867828 : Int) = (-248374446019242966957 : Int) * 736956903669242966957 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P03AtanReduced - ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-248374446019242966957) (2947827614676971867828) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122145614412500000000 : Int) * (1 : Int) * (736956903669242966957 : Int) = (30536403603125000000 : Int) * 736956903669242966957 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P03AtanReduced * ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (30536403603125000000) (736956903669242966957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 736956903669242966957 + (30536403603125000000 : Int) * 1) * (736956903669242966957 : Int) = (767493307272367966957 : Int) * 1 * 736956903669242966957 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P03AtanReduced * ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (767493307272367966957) (736956903669242966957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2947827614676971867828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (736956903669242966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3069973229089471867828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (767493307272367966957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-248374446019242966957 : Int) * 736956903669242966957 * (3069973229089471867828 : Int) = (-248374446019242966957 : Int) * 2947827614676971867828 * (767493307272367966957 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P03AtanReduced - ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P03AtanReduced * ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-248374446019242966957) (3069973229089471867828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P03AtanRatio = N3.frac (-248374446019242966957) (3069973229089471867828) := rfl
  have hInt35 : (3069973229089471867828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3069973229089471867828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-248374446019242966957 : Int) * 3069973229089471867828 = (-248374446019242966957 : Int) * 3069973229089471867828 := rfl
  have hBridge38 : ((q11EdgeS003G017082P03AtanReduced - ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P03AtanReduced * ((q11EdgeS003G017082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P03AtanDown_exact : rdn q11EdgeS003G017082P03AtanRatio = q11EdgeS003G017082P03AtanDown := by
  have hBridge1 : q11EdgeS003G017082P03AtanRatio = N3.frac (-248374446019242966957) (3069973229089471867828) := rfl
  have hInt2 : 0 < (3069973229089471867828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-88955365752 : Int) * 3069973229089471867828 ≤ (-248374446019242966957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1922377917023490429024 rfl
  have hInt4 : (-248374446019242966957 : Int) * 1099511627776 < ((-88955365752 : Int)+1) * 3069973229089471867828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147595312065981438803 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P03AtanRatio) = N3.frac (-88955365752) 1099511627776 := root129_rdn_cert (-88955365752 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88955365752 : Int) * 137438953472 = (-11119420719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P03AtanRatio) = q11EdgeS003G017082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P03AtanUp_exact : rup q11EdgeS003G017082P03AtanRatio = q11EdgeS003G017082P03AtanUp := by
  have hBridge1 : q11EdgeS003G017082P03AtanRatio = N3.frac (-248374446019242966957) (3069973229089471867828) := rfl
  have hInt2 : 0 < (3069973229089471867828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-88955365751 : Int)-1) * 3069973229089471867828 < (-248374446019242966957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922377917023490429023 rfl
  have hInt4 : (-248374446019242966957 : Int) * 1099511627776 ≤ (-88955365751 : Int) * 3069973229089471867828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1147595312065981438804 rfl
  have hBridge5 : (rup q11EdgeS003G017082P03AtanRatio) = N3.frac (-88955365751) 1099511627776 := root129_rup_cert (-88955365751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P03AtanUp = N3.frac (-88955365751) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88955365751 : Int) * 1099511627776 = (-88955365751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P03AtanRatio) = q11EdgeS003G017082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P03AtanH0 : Rat := ((83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103 : Rat) / (35 * 2 ^ 370))
def q11EdgeS003G017082P03AtanH1 : Rat := ((4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251 : Rat) / (105 * 2 ^ 296))
def q11EdgeS003G017082P03AtanH2 : Rat := ((46960439800660373989834062857870183948292973626561424434098809342423 : Rat) / (35 * 2 ^ 222))
def q11EdgeS003G017082P03AtanH3 : Rat := ((355005134123949508776422374741788732392620981 : Rat) / (7 * 2 ^ 148))
def q11EdgeS003G017082P03AtanH4 : Rat := ((18788304690193568282725 : Rat) / (9 * 2 ^ 74))
def q11EdgeS003G017082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P03AtanP1 : Rat := ((123641517126126476961 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G017082P03AtanP2 : Rat := ((15287224757250226906555067864593663795521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G017082P03AtanP3 : Rat := ((1890135661634498604463635396457951247167658449689359221491681 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G017082P03AtanP4 : Rat := ((233699240778684258970574931591626880505509133038613442862232385176400399699661441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G017082P03AtanP5 : Rat := ((28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G017082P03AtanP6 : Rat := ((3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G017082P03AtanH6_exact : hsum (-q11EdgeS003G017082P03AtanDown ^ 2) 6 0 = q11EdgeS003G017082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge8 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (-123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P03AtanH5_exact : hsum (-q11EdgeS003G017082P03AtanDown ^ 2) 5 1 = q11EdgeS003G017082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge8 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (-123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-123641517126126476961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH6)) = q11EdgeS003G017082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P03AtanDown ^ 2) 5 0 q11EdgeS003G017082P03AtanH6 q11EdgeS003G017082P03AtanH5 q11EdgeS003G017082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_83bee6a2bf8568e4 : q11EdgeS003G017082P03AtanH4 = N3.frac (18788304690193568282725) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanH4_exact : hsum (-q11EdgeS003G017082P03AtanDown ^ 2) 4 2 = q11EdgeS003G017082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge8 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (-123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P03AtanH4 = N3.frac (18788304690193568282725) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_83bee6a2bf8568e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-123641517126126476961 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-11240137920556952451 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH5) = N3.frac (-11240137920556952451) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-11240137920556952451 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18788304690193568282725 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH5)) = N3.frac (18788304690193568282725) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18788304690193568282725 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18788304690193568282725 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH5)) = q11EdgeS003G017082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P03AtanDown ^ 2) 4 1 q11EdgeS003G017082P03AtanH5 q11EdgeS003G017082P03AtanH4 q11EdgeS003G017082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_25c42dbc1d439461 : q11EdgeS003G017082P03AtanH3 = N3.frac (355005134123949508776422374741788732392620981) (((7 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanH3_exact : hsum (-q11EdgeS003G017082P03AtanDown ^ 2) 3 3 = q11EdgeS003G017082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge8 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (-123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P03AtanH3 = N3.frac (355005134123949508776422374741788732392620981) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_25c42dbc1d439461
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P03AtanH4 = N3.frac (18788304690193568282725) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_83bee6a2bf8568e4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-123641517126126476961 : Int) * (18788304690193568282725 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (-258112721791494498307016802940721671866525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH4) = N3.frac (-258112721791494498307016802940721671866525) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 148 : Nat) : Int) + (-258112721791494498307016802940721671866525 : Int) * 7) * (((7 * 2 ^ 148 : Nat) : Int) : Int) = (355005134123949508776422374741788732392620981 : Int) * 7 * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH4)) = N3.frac (355005134123949508776422374741788732392620981) (((7 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (355005134123949508776422374741788732392620981 : Int) * ((7 * 2 ^ 148 : Nat) : Int) = (355005134123949508776422374741788732392620981 : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH4)) = q11EdgeS003G017082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P03AtanDown ^ 2) 3 2 q11EdgeS003G017082P03AtanH4 q11EdgeS003G017082P03AtanH3 q11EdgeS003G017082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84ffddb8dda51702 : q11EdgeS003G017082P03AtanH2 = N3.frac (46960439800660373989834062857870183948292973626561424434098809342423) (((35 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanH2_exact : hsum (-q11EdgeS003G017082P03AtanDown ^ 2) 2 4 = q11EdgeS003G017082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge8 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (-123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P03AtanH2 = N3.frac (46960439800660373989834062857870183948292973626561424434098809342423) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_84ffddb8dda51702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P03AtanH3 = N3.frac (355005134123949508776422374741788732392620981) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_25c42dbc1d439461
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-123641517126126476961 : Int) * (355005134123949508776422374741788732392620981 : Int) * (((7 * 2 ^ 222 : Nat) : Int) : Int) = (-43893373370649130166642708882833946114405822576915481566501718741 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH3) = N3.frac (-43893373370649130166642708882833946114405822576915481566501718741) (((7 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 222 : Nat) : Int) + (-43893373370649130166642708882833946114405822576915481566501718741 : Int) * 5) * (((35 * 2 ^ 222 : Nat) : Int) : Int) = (46960439800660373989834062857870183948292973626561424434098809342423 : Int) * 5 * ((7 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH3)) = N3.frac (46960439800660373989834062857870183948292973626561424434098809342423) (((35 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (46960439800660373989834062857870183948292973626561424434098809342423 : Int) * ((35 * 2 ^ 222 : Nat) : Int) = (46960439800660373989834062857870183948292973626561424434098809342423 : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH3)) = q11EdgeS003G017082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P03AtanDown ^ 2) 2 3 q11EdgeS003G017082P03AtanH3 q11EdgeS003G017082P03AtanH2 q11EdgeS003G017082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c3ae00e304f532e2 : q11EdgeS003G017082P03AtanH1 = N3.frac (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251) (((105 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanH1_exact : hsum (-q11EdgeS003G017082P03AtanDown ^ 2) 1 5 = q11EdgeS003G017082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge8 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (-123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P03AtanH1 = N3.frac (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c3ae00e304f532e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P03AtanH2 = N3.frac (46960439800660373989834062857870183948292973626561424434098809342423) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_84ffddb8dda51702
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-123641517126126476961 : Int) * (46960439800660373989834062857870183948292973626561424434098809342423 : Int) * (((35 * 2 ^ 296 : Nat) : Int) : Int) = (-5806260021863781070486844202634874509692182392912251764101523431529658115015646069416503 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH2) = N3.frac (-5806260021863781070486844202634874509692182392912251764101523431529658115015646069416503) (((35 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 296 : Nat) : Int) + (-5806260021863781070486844202634874509692182392912251764101523431529658115015646069416503 : Int) * 3) * (((105 * 2 ^ 296 : Nat) : Int) : Int) = (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251 : Int) * 3 * ((35 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH2)) = N3.frac (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251) (((105 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251 : Int) * ((105 * 2 ^ 296 : Nat) : Int) = (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251 : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH2)) = q11EdgeS003G017082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P03AtanDown ^ 2) 1 4 q11EdgeS003G017082P03AtanH2 q11EdgeS003G017082P03AtanH1 q11EdgeS003G017082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2911feba70fb2112 : q11EdgeS003G017082P03AtanH0 = N3.frac (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103) (((35 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanH0_exact : hsum (-q11EdgeS003G017082P03AtanDown ^ 2) 0 6 = q11EdgeS003G017082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge8 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (-123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P03AtanH0 = N3.frac (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2911feba70fb2112
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P03AtanH1 = N3.frac (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c3ae00e304f532e2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-123641517126126476961 : Int) * (4438597418166096970500764410787610103771010563965498792974252662668120118887252106567932251 : Int) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (-182931639564721414134433024610182612374955804123081663180229213821505342053881253127172796947501263612386789737 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH1) = N3.frac (-182931639564721414134433024610182612374955804123081663180229213821505342053881253127172796947501263612386789737) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 370 : Nat) : Int) + (-182931639564721414134433024610182612374955804123081663180229213821505342053881253127172796947501263612386789737 : Int) * 1) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103 : Int) * 1 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH1)) = N3.frac (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103 : Int) * ((35 * 2 ^ 370 : Nat) : Int) = (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103 : Int) * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P03AtanDown ^ 2)) * q11EdgeS003G017082P03AtanH1)) = q11EdgeS003G017082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P03AtanDown ^ 2) 0 5 q11EdgeS003G017082P03AtanH1 q11EdgeS003G017082P03AtanH0 q11EdgeS003G017082P03AtanH1_exact hBridge33
theorem q11EdgeS003G017082P03AtanP0_exact : (q11EdgeS003G017082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b80f2df27a341d5 : q11EdgeS003G017082P03AtanP1 = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanP1_exact : (q11EdgeS003G017082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P03AtanP1 = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5b80f2df27a341d5
  have hBridge2 : q11EdgeS003G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge10 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (123641517126126476961 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03AtanP0 * (q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123641517126126476961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (123641517126126476961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P03AtanP0 * (q11EdgeS003G017082P03AtanDown ^ 2)) = q11EdgeS003G017082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03AtanDown ^ 2) 0 q11EdgeS003G017082P03AtanP0 q11EdgeS003G017082P03AtanP1 q11EdgeS003G017082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e49fb5e67401d1f7 : q11EdgeS003G017082P03AtanP2 = N3.frac (15287224757250226906555067864593663795521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanP2_exact : (q11EdgeS003G017082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P03AtanP2 = N3.frac (15287224757250226906555067864593663795521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e49fb5e67401d1f7
  have hBridge2 : q11EdgeS003G017082P03AtanP1 = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5b80f2df27a341d5
  have hBridge3 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge10 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123641517126126476961 : Int) * (123641517126126476961 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (15287224757250226906555067864593663795521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03AtanP1 * (q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (15287224757250226906555067864593663795521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15287224757250226906555067864593663795521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (15287224757250226906555067864593663795521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P03AtanP1 * (q11EdgeS003G017082P03AtanDown ^ 2)) = q11EdgeS003G017082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03AtanDown ^ 2) 1 q11EdgeS003G017082P03AtanP1 q11EdgeS003G017082P03AtanP2 q11EdgeS003G017082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddfcc6f198c3b2ed : q11EdgeS003G017082P03AtanP3 = N3.frac (1890135661634498604463635396457951247167658449689359221491681) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanP3_exact : (q11EdgeS003G017082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P03AtanP3 = N3.frac (1890135661634498604463635396457951247167658449689359221491681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ddfcc6f198c3b2ed
  have hBridge2 : q11EdgeS003G017082P03AtanP2 = N3.frac (15287224757250226906555067864593663795521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e49fb5e67401d1f7
  have hBridge3 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge10 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15287224757250226906555067864593663795521 : Int) * (123641517126126476961 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1890135661634498604463635396457951247167658449689359221491681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03AtanP2 * (q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (1890135661634498604463635396457951247167658449689359221491681) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1890135661634498604463635396457951247167658449689359221491681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1890135661634498604463635396457951247167658449689359221491681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P03AtanP2 * (q11EdgeS003G017082P03AtanDown ^ 2)) = q11EdgeS003G017082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03AtanDown ^ 2) 2 q11EdgeS003G017082P03AtanP2 q11EdgeS003G017082P03AtanP3 q11EdgeS003G017082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9ef1fcf06d5aad6 : q11EdgeS003G017082P03AtanP4 = N3.frac (233699240778684258970574931591626880505509133038613442862232385176400399699661441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanP4_exact : (q11EdgeS003G017082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P03AtanP4 = N3.frac (233699240778684258970574931591626880505509133038613442862232385176400399699661441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b9ef1fcf06d5aad6
  have hBridge2 : q11EdgeS003G017082P03AtanP3 = N3.frac (1890135661634498604463635396457951247167658449689359221491681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ddfcc6f198c3b2ed
  have hBridge3 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge10 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1890135661634498604463635396457951247167658449689359221491681 : Int) * (123641517126126476961 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (233699240778684258970574931591626880505509133038613442862232385176400399699661441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03AtanP3 * (q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (233699240778684258970574931591626880505509133038613442862232385176400399699661441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233699240778684258970574931591626880505509133038613442862232385176400399699661441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (233699240778684258970574931591626880505509133038613442862232385176400399699661441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P03AtanP3 * (q11EdgeS003G017082P03AtanDown ^ 2)) = q11EdgeS003G017082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03AtanDown ^ 2) 3 q11EdgeS003G017082P03AtanP3 q11EdgeS003G017082P03AtanP4 q11EdgeS003G017082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a4e8985e9301b412 : q11EdgeS003G017082P03AtanP5 = N3.frac (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanP5_exact : (q11EdgeS003G017082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P03AtanP5 = N3.frac (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a4e8985e9301b412
  have hBridge2 : q11EdgeS003G017082P03AtanP4 = N3.frac (233699240778684258970574931591626880505509133038613442862232385176400399699661441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b9ef1fcf06d5aad6
  have hBridge3 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge10 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233699240778684258970574931591626880505509133038613442862232385176400399699661441 : Int) * (123641517126126476961 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03AtanP4 * (q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P03AtanP4 * (q11EdgeS003G017082P03AtanDown ^ 2)) = q11EdgeS003G017082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03AtanDown ^ 2) 4 q11EdgeS003G017082P03AtanP4 q11EdgeS003G017082P03AtanP5 q11EdgeS003G017082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b35f816f333eeffc : q11EdgeS003G017082P03AtanP6 = N3.frac (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanP6_exact : (q11EdgeS003G017082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P03AtanP6 = N3.frac (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b35f816f333eeffc
  have hBridge2 : q11EdgeS003G017082P03AtanP5 = N3.frac (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a4e8985e9301b412
  have hBridge3 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11119420719 : Int) * (-11119420719 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123641517126126476961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P03AtanDown ^ 2) = (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanDown) := pow_two q11EdgeS003G017082P03AtanDown
  have hBridge10 : (q11EdgeS003G017082P03AtanDown ^ 2) = N3.frac (123641517126126476961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28894928681100444951018654793105548689994354870835383353848996434286700844251827885276537057786560801 : Int) * (123641517126126476961 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P03AtanP5 * (q11EdgeS003G017082P03AtanDown ^ 2)) = N3.frac (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P03AtanP5 * (q11EdgeS003G017082P03AtanDown ^ 2)) = q11EdgeS003G017082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P03AtanDown ^ 2) 5 q11EdgeS003G017082P03AtanP5 q11EdgeS003G017082P03AtanP6 q11EdgeS003G017082P03AtanP5_exact hBridge19
def q11EdgeS003G017082P03AtanSeries : QI := ⟨((-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509 : Rat) / (455 * 2 ^ 481)), ((-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS003G017082P03AtanShifted : QI := ⟨((44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227 : Rat) / (43392181396484375 * 2 ^ 481)), ((44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109 : Rat) / (43392181396484375 * 2 ^ 481))⟩
def q11EdgeS003G017082P03AtanPositive : QI := ⟨((381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571 : Rat) / (43392181396484375 * 2 ^ 481)), ((381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533 : Rat) / (43392181396484375 * 2 ^ 481))⟩
def q11EdgeS003G017082P03AtanValue : QI := ⟨((1546513975363 : Rat) / 1099511627776), ((1546513975365 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_67dbef9ea0c1a70c : q11EdgeS003G017082P03AtanSeries.lo = N3.frac (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e4fb123218343f1 : q11EdgeS003G017082P03AtanSeries.hi = N3.frac (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanSeries_exact : atser q11EdgeS003G017082P03AtanRatio = q11EdgeS003G017082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P03AtanRatio q11EdgeS003G017082P03AtanDown q11EdgeS003G017082P03AtanUp q11EdgeS003G017082P03AtanH0 q11EdgeS003G017082P03AtanP6 q11EdgeS003G017082P03AtanSeries
    q11EdgeS003G017082P03AtanDown_exact q11EdgeS003G017082P03AtanUp_exact q11EdgeS003G017082P03AtanH0_exact q11EdgeS003G017082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P03AtanDown = N3.frac (-11119420719) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G017082P03AtanUp = N3.frac (-88955365751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P03AtanH0 = N3.frac (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2911feba70fb2112
  have hBridge7 : q11EdgeS003G017082P03AtanP6 = N3.frac (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b35f816f333eeffc
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11119420719 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11119420718 rfl
  have hBridge11 : q11EdgeS003G017082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-11119420719 : Int) * (83988834527049461473424551564319656448769506748751102502969079205892866118053685360611799305162609053052162750103 : Int) * (((35 * 2 ^ 407 : Nat) : Int) : Int) = (-933907186804736347845389226547579849055409615397473336545607138338357202407379248953093827709694918768605188671255317584057 : Int) * 137438953472 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanH0) = N3.frac (-933907186804736347845389226547579849055409615397473336545607138338357202407379248953093827709694918768605188671255317584057) (((35 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P03AtanDown) = N3.frac (11119420719) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11119420719) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11119420719 : Int) * (3572612819382483799705490560160394318392103966156262585982914817465636864750509454259720425385915541981154503522752205761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (39725385004806595148127077832706404547139043607280020990182942001339505624437015591500918105183642848289363694011049364641814562159 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P03AtanDown) * q11EdgeS003G017082P03AtanP6) = N3.frac (39725385004806595148127077832706404547139043607280020990182942001339505624437015591500918105183642848289363694011049364641814562159) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (39725385004806595148127077832706404547139043607280020990182942001339505624437015591500918105183642848289363694011049364641814562159 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (39725385004806595148127077832706404547139043607280020990182942001339505624437015591500918105183642848289363694011049364641814562159 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P03AtanDown) * q11EdgeS003G017082P03AtanP6) / (13 : Rat)) = N3.frac (39725385004806595148127077832706404547139043607280020990182942001339505624437015591500918105183642848289363694011049364641814562159) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-933907186804736347845389226547579849055409615397473336545607138338357202407379248953093827709694918768605188671255317584057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (39725385004806595148127077832706404547139043607280020990182942001339505624437015591500918105183642848289363694011049364641814562159 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanH0) - (((-q11EdgeS003G017082P03AtanDown) * q11EdgeS003G017082P03AtanP6) / (13 : Rat))) = N3.frac (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-933907186804736347845389226547579849055409615397473336545607138338357202407379248953093827709694918768605188671255317584057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (39725385004806595148127077832706404547139043607280020990182942001339505624437015591500918105183642848289363694011049364641814562159 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (-229333103848042520805090926754804979097607757335042474290852888879983761037865453352000781313039017067576843811807694825527089226454992539287847379 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanH0) + (((-q11EdgeS003G017082P03AtanDown) * q11EdgeS003G017082P03AtanP6) / (13 : Rat))) = N3.frac (-229333103848042520805090926754804979097607757335042474290852888879983761037865453352000781313039017067576843811807694825527089226454992539287847379) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-88955365751 : Int) * 137438953472 - (-11119420719 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G017082P03AtanUp - q11EdgeS003G017082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-229333103848042520805090926754804979097607757335042474290852888879983761037865453352000781313039017067576843811807694825527089226454992539287847379 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 481 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219 : Int) * ((455 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanH0) + (((-q11EdgeS003G017082P03AtanDown) * q11EdgeS003G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P03AtanUp - q11EdgeS003G017082P03AtanDown)) = N3.frac (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P03AtanSeries.lo = N3.frac (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_67dbef9ea0c1a70c
  have hBridge53 : q11EdgeS003G017082P03AtanSeries.hi = N3.frac (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e4fb123218343f1
  have hInt54 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanH0) - (((-q11EdgeS003G017082P03AtanDown) * q11EdgeS003G017082P03AtanP6) / (13 : Rat))) = q11EdgeS003G017082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P03AtanDown * q11EdgeS003G017082P03AtanH0) + (((-q11EdgeS003G017082P03AtanDown) * q11EdgeS003G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P03AtanUp - q11EdgeS003G017082P03AtanDown)) = q11EdgeS003G017082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_77dc826a6ea6e14e : q11EdgeS003G017082P03AtanShifted.lo = N3.frac (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f4916c361c8b712 : q11EdgeS003G017082P03AtanShifted.hi = N3.frac (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanShifted_exact : atanS q11EdgeS003G017082P03AtanReduced = q11EdgeS003G017082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P03AtanReduced q11EdgeS003G017082P03AtanRatio q11EdgeS003G017082P03AtanIndex q11EdgeS003G017082P03AtanSeries q11EdgeS003G017082P03AtanShifted
    q11EdgeS003G017082P03AtanIndex_exact q11EdgeS003G017082P03AtanRatio_exact q11EdgeS003G017082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P03AtanSeries.lo = N3.frac (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_67dbef9ea0c1a70c
  have hBridge9 : q11EdgeS003G017082P03AtanSeries.hi = N3.frac (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e4fb123218343f1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (-229333103848045301582041263216465347993056046783360774023905398481453073843805547117394491904130422131844206666807075080985669999910517466307198509 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) = (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227 : Int) * 1000000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P03AtanSeries.lo) = N3.frac (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (-229333103845458836277321386636055429624255866216832264766534687962576901345465524632535187132465447316992762387353421799504814922081881260061131219 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) = (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109 : Int) * 1000000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P03AtanSeries.hi) = N3.frac (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P03AtanShifted.lo = N3.frac (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77dc826a6ea6e14e
  have hBridge21 : q11EdgeS003G017082P03AtanShifted.hi = N3.frac (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f4916c361c8b712
  have hInt22 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) = (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P03AtanSeries.lo) = q11EdgeS003G017082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) = (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P03AtanSeries.hi) = q11EdgeS003G017082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6347e8fc8b1d8db5 : q11EdgeS003G017082P03AtanPositive.lo = N3.frac (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b1958f46887dffc : q11EdgeS003G017082P03AtanPositive.hi = N3.frac (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P03AtanPositive_exact : atanP q11EdgeS003G017082P03AtanMagnitude = q11EdgeS003G017082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P03AtanMagnitude q11EdgeS003G017082P03AtanReduced q11EdgeS003G017082P03AtanShifted q11EdgeS003G017082P03AtanPositive
    q11EdgeS003G017082P03AtanReduced_exact q11EdgeS003G017082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P03AtanMagnitude = N3.frac (736956903669242966957) (122145614412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122145614412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122145614412499999999 rfl
  have hInt7 : (1 : Int) * 122145614412500000000 < (736956903669242966957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614811289256742966956 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P03AtanShifted.lo = N3.frac (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77dc826a6ea6e14e
  have hBridge24 : q11EdgeS003G017082P03AtanShifted.hi = N3.frac (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f4916c361c8b712
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) - (44498455223699735453405193076252757193757549889599456401305183961155656113204712060017076020476464942714516930276308345127223744376616318477194596682131306366109 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) = (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P03AtanShifted.hi) = N3.frac (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) - (44498455223453070899724634018827732757768676643907005693504017508888350739735961282641141292205271605896737256983270103836965327965254980823483029210025833872227 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) = (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P03AtanShifted.lo) = N3.frac (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P03AtanPositive.lo = N3.frac (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6347e8fc8b1d8db5
  have hBridge46 : q11EdgeS003G017082P03AtanPositive.hi = N3.frac (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b1958f46887dffc
  have hInt47 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) = (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P03AtanShifted.hi) = q11EdgeS003G017082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) = (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P03AtanShifted.lo) = q11EdgeS003G017082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P03AtanValue_exact : atanI q11EdgeS003G017082P03AtanArgument = q11EdgeS003G017082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P03AtanArgument q11EdgeS003G017082P03AtanMagnitude q11EdgeS003G017082P03AtanPositive q11EdgeS003G017082P03AtanValue
    q11EdgeS003G017082P03AtanMagnitude_exact q11EdgeS003G017082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P03AtanArgument = N3.frac (736956903669242966957) (122145614412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122145614412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122145614412499999999 rfl
  have hInt7 : (0 : Int) * 122145614412500000000 ≤ (736956903669242966957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736956903669242966957 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P03AtanPositive.lo = N3.frac (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6347e8fc8b1d8db5
  have hBridge10 : q11EdgeS003G017082P03AtanPositive.hi = N3.frac (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533) (((43392181396484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b1958f46887dffc
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1546513975363 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) ≤ (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127574036312339519029310161668091056102877977100983867367033038313068410754371339200652844698615868979368716376777633825715888534833597567504829665943671952900096 rfl
  have hInt13 : (381060050022693967568244401326455641616541454987318901126373919914983441209542732422326134127775540768449617349379688186384075120372025387491114960719380933065571 : Int) * 1099511627776 < ((1546513975363 : Int)+1) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 143344922426707810926482597188852202013960889116164317150048492568726354939864149148258302780229507393487662876655596272518064737809714851311170334056328047099903 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P03AtanPositive.lo) = N3.frac (1546513975363) 1099511627776 := root129_rdn_cert (1546513975363 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1546513975365 : Int)-1) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) < (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127865623994636936821350830357851448638039583151511681483493923694068988245756115186856651826180345095352679556666130925661704355129303036321825040913944027332607 rfl
  have hInt17 : (381060050022940632123279555177575902702309292027296068124759280698336487505596890854111042684517911547011952760066953309538615433050552875635996294554702967653533 : Int) * 1099511627776 ≤ (1546513975365 : Int) * ((43392181396484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143053334744410393134441928499091809478799283065636503033587607187725777448479373162054495652665031277503699696767099172572248917514009382494174959086055972667392 rfl
  have hBridge18 : (rup q11EdgeS003G017082P03AtanPositive.hi) = N3.frac (1546513975365) 1099511627776 := root129_rup_cert (1546513975365 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P03AtanValue.lo = N3.frac (1546513975363) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G017082P03AtanValue.hi = N3.frac (1546513975365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1546513975363 : Int) * 1099511627776 = (1546513975363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P03AtanPositive.lo) = q11EdgeS003G017082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1546513975365 : Int) * 1099511627776 = (1546513975365 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P03AtanPositive.hi) = q11EdgeS003G017082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P03 : EV := ⟨⟨((-23837438325 : Rat) / 68719476736), ((-381399013189 : Rat) / 1099511627776)⟩, ⟨((1248030433435 : Rat) / 2199023255552), ((1248030433445 : Rat) / 2199023255552)⟩, ⟨((1546513975363 : Rat) / 1099511627776), ((1546513975365 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G017082P03AtU_exact : edge q11EdgeS003G017082P03U q11EdgeS003G017082Y = q11EdgeS003G017082P03 := by
  refine q11Edge082_exact q11EdgeS003G017082P03U q11EdgeS003G017082Y q11EdgeS003G017082P03LogArgument q11EdgeS003G017082P03AtanArgument q11EdgeS003G017082P03LogValue q11EdgeS003G017082P03AtanValue q11EdgeS003G017082P03
    q11EdgeS003G017082P03LogArgument_exact q11EdgeS003G017082P03AtanArgument_exact q11EdgeS003G017082P03LogValue_exact q11EdgeS003G017082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P03U = N3.frac (2210870711007728900871) (1270484118927078301250) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (1270484118927078301250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270484118927078301249 rfl
  have hInt18 : (0 : Int) * 1270484118927078301250 ≤ (2210870711007728900871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2210870711007728900871 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P03LogValue.lo = N3.frac (1248030433435) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G017082P03LogValue.hi = N3.frac (1248030433445) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1248030433435 : Int) * (2199023255552 : Int) = (1248030433435 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.lo) = N3.frac (1248030433435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1248030433445 : Int) * (2199023255552 : Int) = (1248030433445 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.hi) = N3.frac (1248030433445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P03AtanValue.lo = N3.frac (1546513975363) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G017082P03AtanValue.hi = N3.frac (1546513975365) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1248030433435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-950992822117 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.lo) - (1 : Rat)) = N3.frac (-950992822117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2210870711007728900871 : Int) * (-950992822117 : Int) * (2793824123330138067302392791040000 : Int) = (-2102522176797058444438174829363907 : Int) * 1270484118927078301250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2102522176797058444438174829363907) (2793824123330138067302392791040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (1546513975363 : Int) * (8730700385406681460319977472 : Int) = (3541873119716841050985703125 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.lo) = N3.frac (3541873119716841050985703125) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2102522176797058444438174829363907 : Int) * 8730700385406681460319977472 + (3541873119716841050985703125 : Int) * 2793824123330138067302392791040000) * (2793824123330138067302392791040000 : Int) = (-969122778487669308122749829363907 : Int) * 2793824123330138067302392791040000 * 8730700385406681460319977472 := rfl
  have hBridge57 : ((q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.lo)) = N3.frac (-969122778487669308122749829363907) (2793824123330138067302392791040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1248030433445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-950992822107 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.hi) - (1 : Rat)) = N3.frac (-950992822107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1270484118927078301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2210870711007728900871 : Int) * (-950992822107 : Int) * (2793824123330138067302392791040000 : Int) = (-2102522176774949737328097540355197 : Int) * 1270484118927078301250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2102522176774949737328097540355197) (2793824123330138067302392791040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (1546513975365 : Int) * (8730700385406681460319977472 : Int) = (3541873119721421511526171875 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.hi) = N3.frac (3541873119721421511526171875) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2102522176774949737328097540355197 : Int) * 8730700385406681460319977472 + (3541873119721421511526171875 : Int) * 2793824123330138067302392791040000) * (2793824123330138067302392791040000 : Int) = (-969122778464094853639722540355197 : Int) * 2793824123330138067302392791040000 * 8730700385406681460319977472 := rfl
  have hBridge77 : ((q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.hi)) = N3.frac (-969122778464094853639722540355197) (2793824123330138067302392791040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2793824123330138067302392791040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-381399013200 : Int) * 2793824123330138067302392791040000 ≤ (-969122778487669308122749829363907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692600170447432800314173494919168 rfl
  have hInt80 : (-969122778487669308122749829363907 : Int) * 1099511627776 < ((-381399013200 : Int)+1) * 2793824123330138067302392791040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101223952882705266988219296120831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.lo))) = N3.frac (-381399013200) 1099511627776 := root129_rdn_cert (-381399013200 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2793824123330138067302392791040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-381399013189 : Int)-1) * 2793824123330138067302392791040000 < (-969122778464094853639722540355197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674745759710607229485371126448127 rfl
  have hInt84 : (-969122778464094853639722540355197 : Int) * 1099511627776 ≤ (-381399013189 : Int) * 2793824123330138067302392791040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2119078363619530837817021664591872 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.hi))) = N3.frac (-381399013189) 1099511627776 := root129_rup_cert (-381399013189 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P03.g.lo = N3.frac (-23837438325) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-381399013200 : Int) * 68719476736 = (-23837438325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.lo))) = q11EdgeS003G017082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P03.g.hi = N3.frac (-381399013189) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-381399013189 : Int) * 1099511627776 = (-381399013189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P03AtanValue.hi))) = q11EdgeS003G017082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P03.l.lo = N3.frac (1248030433435) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1248030433435 : Int) * 2199023255552 = (1248030433435 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.lo) = q11EdgeS003G017082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P03.l.hi = N3.frac (1248030433445) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1248030433445 : Int) * 2199023255552 = (1248030433445 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P03LogValue.hi) = q11EdgeS003G017082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P03.a.lo = N3.frac (1546513975363) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1546513975363 : Int) * 1099511627776 = (1546513975363 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G017082P03AtanValue.lo = q11EdgeS003G017082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P03.a.hi = N3.frac (1546513975365) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1546513975365 : Int) * 1099511627776 = (1546513975365 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G017082P03AtanValue.hi = q11EdgeS003G017082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P03_exact : edge (q11EdgeS003G017082X - pinnedEdge 3) q11EdgeS003G017082Y = q11EdgeS003G017082P03 := by
  rw [q11EdgeS003G017082P03U_exact]
  exact q11EdgeS003G017082P03AtU_exact

end Li2Lean.P0.Q11Data
end
