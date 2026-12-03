/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G027.Coordinates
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
def q11EdgeS001G027082E0U : Rat := ((751873967119392406729 : Rat) / 313339100403512605000)
def q11EdgeS001G027082E0LogArgument : Rat := ((566689564439997065180932244670542964479441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082E0AtanArgument : Rat := ((751873967119392406729 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082E0U_exact : q11EdgeS001G027082X = q11EdgeS001G027082E0U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082E0U = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751873967119392406729 : Int) * 313339100403512605000 = (751873967119392406729 : Int) * 313339100403512605000 := rfl
  have hBridge6 : q11EdgeS001G027082X = q11EdgeS001G027082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G027082E0LogArgument_exact : q11EdgeS001G027082E0U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082E0LogArgument := by
  have hBridge1 : q11EdgeS001G027082E0U = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751873967119392406729 : Int) * (751873967119392406729 : Int) * (98181391841682553141533422393886025000000 : Int) = (565314462431853173968275994670542964479441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082E0U * q11EdgeS001G027082E0U) = N3.frac (565314462431853173968275994670542964479441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0U ^ 2) = (q11EdgeS001G027082E0U * q11EdgeS001G027082E0U) := pow_two q11EdgeS001G027082E0U
  have hBridge8 : (q11EdgeS001G027082E0U ^ 2) = N3.frac (565314462431853173968275994670542964479441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt10 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7416473577500000 : Int) * (7416473577500000 : Int) * (3927255673667302125661336895755441 : Int) = (55004080325755648506250000000000 : Int) * 62667820080702521 * 62667820080702521 := rfl
  have hBridge14 : (q11EdgeS001G027082Y * q11EdgeS001G027082Y) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G027082Y ^ 2) = (q11EdgeS001G027082Y * q11EdgeS001G027082Y) := pow_two q11EdgeS001G027082Y
  have hBridge16 : (q11EdgeS001G027082Y ^ 2) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := hBridge15.trans hBridge14
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565314462431853173968275994670542964479441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (566689564439997065180932244670542964479441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082E0U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (566689564439997065180932244670542964479441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082E0LogArgument = N3.frac (566689564439997065180932244670542964479441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566689564439997065180932244670542964479441 : Int) * 98181391841682553141533422393886025000000 = (566689564439997065180932244670542964479441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082E0U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082E0AtanArgument_exact : q11EdgeS001G027082E0U / q11EdgeS001G027082Y = q11EdgeS001G027082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G027082E0U = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751873967119392406729 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (751873967119392406729 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082E0U / q11EdgeS001G027082Y) = N3.frac (751873967119392406729) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082E0AtanArgument = N3.frac (751873967119392406729) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751873967119392406729 : Int) * 37082367887500000000 = (751873967119392406729 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082E0U / q11EdgeS001G027082Y) = q11EdgeS001G027082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082E0LogK : Int := 3
def q11EdgeS001G027082E0LogDown : Rat := ((793278840513 : Rat) / 1099511627776)
def q11EdgeS001G027082E0LogUp : Rat := ((396639420257 : Rat) / 549755813888)
def q11EdgeS001G027082E0LogY : Rat := ((-306232787263 : Rat) / 1892790468289)
theorem q11EdgeS001G027082E0LogK_exact : logRed q11EdgeS001G027082E0LogArgument = q11EdgeS001G027082E0LogK := by
  have hBridge1 : q11EdgeS001G027082E0LogArgument = N3.frac (566689564439997065180932244670542964479441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (44095117582861012855404599209386653410161 : Int) * 566689564439997065180932244670542964479441 + (-254510987349369555561753187934064348139073 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082E0LogArgument.num = (566689564439997065180932244670542964479441 : Int) ∧ q11EdgeS001G027082E0LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (44095117582861012855404599209386653410161) (-254510987349369555561753187934064348139073) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 566689564439997065180932244670542964479441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (566689564439997065180932244670542964479441 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 566689564439997065180932244670542964479441 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566689564439997065180932244670542964479441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (566689564439997065180932244670542964479441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082E0LogArgument / pow2z (2 : Int)) = N3.frac (566689564439997065180932244670542964479441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392725567366730212566133689575544100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392725567366730212566133689575544099999999 rfl
  have hInt41 : (4 : Int) * 392725567366730212566133689575544100000000 < (566689564439997065180932244670542964479441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129166423853070345278261975709452493438322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G027082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 566689564439997065180932244670542964479441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G027082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G027082E0LogDown_exact : rdn (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK) = q11EdgeS001G027082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogArgument = N3.frac (566689564439997065180932244670542964479441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785451134733460425132267379151088200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566689564439997065180932244670542964479441 : Int) * 1 * (785451134733460425132267379151088200000000 : Int) = (566689564439997065180932244670542964479441 : Int) * 98181391841682553141533422393886025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK) = N3.frac (566689564439997065180932244670542964479441) (785451134733460425132267379151088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785451134733460425132267379151088200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793278840513 : Int) * 785451134733460425132267379151088200000000 ≤ (566689564439997065180932244670542964479441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113991664652473099205598174338475796553216 rfl
  have hInt18 : (566689564439997065180932244670542964479441 : Int) * 1099511627776 < ((793278840513 : Int)+1) * 785451134733460425132267379151088200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671459470080987325926669204812612403446783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK)) = N3.frac (793278840513) 1099511627776 := root129_rdn_cert (793278840513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082E0LogDown = N3.frac (793278840513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793278840513 : Int) * 1099511627776 = (793278840513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK)) = q11EdgeS001G027082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082E0LogUp_exact : rup (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK) = q11EdgeS001G027082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogArgument = N3.frac (566689564439997065180932244670542964479441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785451134733460425132267379151088200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566689564439997065180932244670542964479441 : Int) * 1 * (785451134733460425132267379151088200000000 : Int) = (566689564439997065180932244670542964479441 : Int) * 98181391841682553141533422393886025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK) = N3.frac (566689564439997065180932244670542964479441) (785451134733460425132267379151088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785451134733460425132267379151088200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793278840514 : Int)-1) * 785451134733460425132267379151088200000000 < (566689564439997065180932244670542964479441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113991664652473099205598174338475796553215 rfl
  have hInt18 : (566689564439997065180932244670542964479441 : Int) * 1099511627776 ≤ (793278840514 : Int) * 785451134733460425132267379151088200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671459470080987325926669204812612403446784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK)) = N3.frac (793278840514) 1099511627776 := root129_rup_cert (793278840514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082E0LogUp = N3.frac (396639420257) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793278840514 : Int) * 549755813888 = (396639420257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082E0LogArgument / pow2z q11EdgeS001G027082E0LogK)) = q11EdgeS001G027082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082E0LogY_exact : logCoordinate q11EdgeS001G027082E0LogDown = q11EdgeS001G027082E0LogY := by
  have hBridge1 : q11EdgeS001G027082E0LogDown = N3.frac (793278840513) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793278840513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306232787263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082E0LogDown - (1 : Rat)) = N3.frac (-306232787263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793278840513 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892790468289 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082E0LogDown + (1 : Rat)) = N3.frac (1892790468289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306232787263 : Int) * 1099511627776 * (1892790468289 : Int) = (-306232787263 : Int) * 1099511627776 * (1892790468289 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082E0LogDown - (1 : Rat)) / (q11EdgeS001G027082E0LogDown + (1 : Rat))) = N3.frac (-306232787263) (1892790468289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082E0LogDown = ((q11EdgeS001G027082E0LogDown - (1 : Rat)) / (q11EdgeS001G027082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082E0LogDown = N3.frac (-306232787263) (1892790468289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt23 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306232787263 : Int) * 1892790468289 = (-306232787263 : Int) * 1892790468289 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082E0LogDown = q11EdgeS001G027082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082E0LogH0 : Rat := ((294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484 : Rat) / 292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495)
def q11EdgeS001G027082E0LogH1 : Rat := ((27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781 : Rat) / 81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095)
def q11EdgeS001G027082E0LogH2 : Rat := ((4639392926378604803069605445109627284739281874641163893119473579418913666464 : Rat) / 22762525249797129874816967111934356721754817596586096464109449293385420771695)
def q11EdgeS001G027082E0LogH3 : Rat := ((185304430959106124145811098447537564557915347652825 : Rat) / 1270706804933898177243533496956805432521201323618659)
def q11EdgeS001G027082E0LogH4 : Rat := ((40253220005256403395743252 : Rat) / 354682919927723499544164579)
def q11EdgeS001G027082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082E0LogP1 : Rat := ((93778519994865815031169 : Rat) / 3582655756845691914587521)
def q11EdgeS001G027082E0LogP2 : Rat := ((8794410812427447464459925235054170176441506561 : Rat) / 12835422272059577547914479767240458914355568925441)
def q11EdgeS001G027082E0LogP3 : Rat := ((824726830216291498791914564106265127751638166804939813866617532999809 : Rat) / 45984899494539656312761549721079508528797611306234538311332220794718021761)
def q11EdgeS001G027082E0LogP4 : Rat := ((77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721 : Rat) / 164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481)
def q11EdgeS001G027082E0LogP5 : Rat := ((7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849 : Rat) / 590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601)
def q11EdgeS001G027082E0LogP6 : Rat := ((680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481 : Rat) / 2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121)
theorem q11EdgeS001G027082E0LogH6_exact : hsum (q11EdgeS001G027082E0LogY ^ 2) 6 0 = q11EdgeS001G027082E0LogH6 := by
  have hBridge1 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt2 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge6 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge8 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082E0LogH5_exact : hsum (q11EdgeS001G027082E0LogY ^ 2) 5 1 = q11EdgeS001G027082E0LogH5 := by
  have hBridge1 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt2 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge6 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge8 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93778519994865815031169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3582655756845691914587521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH6)) = q11EdgeS001G027082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 5 0 q11EdgeS001G027082E0LogH6 q11EdgeS001G027082E0LogH5 q11EdgeS001G027082E0LogH6_exact hBridge32
theorem q11EdgeS001G027082E0LogH4_exact : hsum (q11EdgeS001G027082E0LogY ^ 2) 4 2 = q11EdgeS001G027082E0LogH4 := by
  have hBridge1 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt2 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge6 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge8 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogH4 = N3.frac (40253220005256403395743252) (354682919927723499544164579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39409213325302611060462731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93778519994865815031169 : Int) * (1 : Int) * (39409213325302611060462731 : Int) = (93778519994865815031169 : Int) * 3582655756845691914587521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH5) = N3.frac (93778519994865815031169) (39409213325302611060462731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39409213325302611060462731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354682919927723499544164579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39409213325302611060462731 + (93778519994865815031169 : Int) * 9) * (354682919927723499544164579 : Int) = (40253220005256403395743252 : Int) * 9 * 39409213325302611060462731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH5)) = N3.frac (40253220005256403395743252) (354682919927723499544164579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354682919927723499544164579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354682919927723499544164579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40253220005256403395743252 : Int) * 354682919927723499544164579 = (40253220005256403395743252 : Int) * 354682919927723499544164579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH5)) = q11EdgeS001G027082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 4 1 q11EdgeS001G027082E0LogH5 q11EdgeS001G027082E0LogH4 q11EdgeS001G027082E0LogH5_exact hBridge32
theorem q11EdgeS001G027082E0LogH3_exact : hsum (q11EdgeS001G027082E0LogY ^ 2) 3 3 = q11EdgeS001G027082E0LogH3 := by
  have hBridge1 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt2 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge6 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge8 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogH3 = N3.frac (185304430959106124145811098447537564557915347652825) (1270706804933898177243533496956805432521201323618659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E0LogH4 = N3.frac (40253220005256403395743252) (354682919927723499544164579) := rfl
  have hInt19 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354682919927723499544164579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1270706804933898177243533496956805432521201323618659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93778519994865815031169 : Int) * (40253220005256403395743252 : Int) * (1270706804933898177243533496956805432521201323618659 : Int) = (3774887397120670253877741739422502769172301421588 : Int) * 3582655756845691914587521 * 354682919927723499544164579 := rfl
  have hBridge23 : ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH4) = N3.frac (3774887397120670253877741739422502769172301421588) (1270706804933898177243533496956805432521201323618659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1270706804933898177243533496956805432521201323618659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1270706804933898177243533496956805432521201323618659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1270706804933898177243533496956805432521201323618659 + (3774887397120670253877741739422502769172301421588 : Int) * 7) * (1270706804933898177243533496956805432521201323618659 : Int) = (185304430959106124145811098447537564557915347652825 : Int) * 7 * 1270706804933898177243533496956805432521201323618659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH4)) = N3.frac (185304430959106124145811098447537564557915347652825) (1270706804933898177243533496956805432521201323618659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1270706804933898177243533496956805432521201323618659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1270706804933898177243533496956805432521201323618659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185304430959106124145811098447537564557915347652825 : Int) * 1270706804933898177243533496956805432521201323618659 = (185304430959106124145811098447537564557915347652825 : Int) * 1270706804933898177243533496956805432521201323618659 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH4)) = q11EdgeS001G027082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 3 2 q11EdgeS001G027082E0LogH4 q11EdgeS001G027082E0LogH3 q11EdgeS001G027082E0LogH4_exact hBridge32
theorem q11EdgeS001G027082E0LogH2_exact : hsum (q11EdgeS001G027082E0LogY ^ 2) 2 4 = q11EdgeS001G027082E0LogH2 := by
  have hBridge1 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt2 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge6 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge8 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogH2 = N3.frac (4639392926378604803069605445109627284739281874641163893119473579418913666464) (22762525249797129874816967111934356721754817596586096464109449293385420771695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E0LogH3 = N3.frac (185304430959106124145811098447537564557915347652825) (1270706804933898177243533496956805432521201323618659) := rfl
  have hInt19 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1270706804933898177243533496956805432521201323618659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4552505049959425974963393422386871344350963519317219292821889858677084154339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93778519994865815031169 : Int) * (185304430959106124145811098447537564557915347652825 : Int) * (4552505049959425974963393422386871344350963519317219292821889858677084154339 : Int) = (17377575283835765621242404544551188077663671064788920059516744148365902425 : Int) * 3582655756845691914587521 * 1270706804933898177243533496956805432521201323618659 := rfl
  have hBridge23 : ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH3) = N3.frac (17377575283835765621242404544551188077663671064788920059516744148365902425) (4552505049959425974963393422386871344350963519317219292821889858677084154339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4552505049959425974963393422386871344350963519317219292821889858677084154339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22762525249797129874816967111934356721754817596586096464109449293385420771695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4552505049959425974963393422386871344350963519317219292821889858677084154339 + (17377575283835765621242404544551188077663671064788920059516744148365902425 : Int) * 5) * (22762525249797129874816967111934356721754817596586096464109449293385420771695 : Int) = (4639392926378604803069605445109627284739281874641163893119473579418913666464 : Int) * 5 * 4552505049959425974963393422386871344350963519317219292821889858677084154339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH3)) = N3.frac (4639392926378604803069605445109627284739281874641163893119473579418913666464) (22762525249797129874816967111934356721754817596586096464109449293385420771695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22762525249797129874816967111934356721754817596586096464109449293385420771695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22762525249797129874816967111934356721754817596586096464109449293385420771695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4639392926378604803069605445109627284739281874641163893119473579418913666464 : Int) * 22762525249797129874816967111934356721754817596586096464109449293385420771695 = (4639392926378604803069605445109627284739281874641163893119473579418913666464 : Int) * 22762525249797129874816967111934356721754817596586096464109449293385420771695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH3)) = q11EdgeS001G027082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 2 3 q11EdgeS001G027082E0LogH3 q11EdgeS001G027082E0LogH2 q11EdgeS001G027082E0LogH3_exact hBridge32
theorem q11EdgeS001G027082E0LogH1_exact : hsum (q11EdgeS001G027082E0LogY ^ 2) 1 5 = q11EdgeS001G027082E0LogH1 := by
  have hBridge1 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt2 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge6 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge8 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogH1 = N3.frac (27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781) (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E0LogH2 = N3.frac (4639392926378604803069605445109627284739281874641163893119473579418913666464) (22762525249797129874816967111934356721754817596586096464109449293385420771695) := rfl
  have hInt19 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22762525249797129874816967111934356721754817596586096464109449293385420771695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93778519994865815031169 : Int) * (4639392926378604803069605445109627284739281874641163893119473579418913666464 : Int) * (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) = (435075402310435016669645156647768895389144800424396703900666548165103016574059530014253648230016416 : Int) * 3582655756845691914587521 * 22762525249797129874816967111934356721754817596586096464109449293385420771695 := rfl
  have hBridge23 : ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH2) = N3.frac (435075402310435016669645156647768895389144800424396703900666548165103016574059530014253648230016416) (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 + (435075402310435016669645156647768895389144800424396703900666548165103016574059530014253648230016416 : Int) * 3) * (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) = (27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781 : Int) * 3 * 81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH2)) = N3.frac (27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781) (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781 : Int) * 81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 = (27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781 : Int) * 81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH2)) = q11EdgeS001G027082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 1 4 q11EdgeS001G027082E0LogH2 q11EdgeS001G027082E0LogH1 q11EdgeS001G027082E0LogH2_exact hBridge32
theorem q11EdgeS001G027082E0LogH0_exact : hsum (q11EdgeS001G027082E0LogY ^ 2) 0 6 = q11EdgeS001G027082E0LogH0 := by
  have hBridge1 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt2 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge6 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge8 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082E0LogH0 = N3.frac (294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484) (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082E0LogH1 = N3.frac (27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781) (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095) := rfl
  have hInt19 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93778519994865815031169 : Int) * (27618506111154137929216408870934742315756259932454278961971617847705977321005448002290652772042355781 : Int) * (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) = (2590022627573192027940324892965580527889720895322606178559333697365749118503724869115075277862807676136593193836314702337989 : Int) * 3582655756845691914587521 * 81550292126531108737640291142860920261101345396089646774212853898622622913294165416829197371437018095 := rfl
  have hBridge23 : ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH1) = N3.frac (2590022627573192027940324892965580527889720895322606178559333697365749118503724869115075277862807676136593193836314702337989) (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 + (2590022627573192027940324892965580527889720895322606178559333697365749118503724869115075277862807676136593193836314702337989 : Int) * 1) * (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) = (294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484 : Int) * 1 * 292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH1)) = N3.frac (294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484) (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484 : Int) * 292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 = (294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484 : Int) * 292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082E0LogY ^ 2) * q11EdgeS001G027082E0LogH1)) = q11EdgeS001G027082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 0 5 q11EdgeS001G027082E0LogH1 q11EdgeS001G027082E0LogH0 q11EdgeS001G027082E0LogH1_exact hBridge32
theorem q11EdgeS001G027082E0LogP0_exact : (q11EdgeS001G027082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082E0LogP0 := by
  have hBridge1 : q11EdgeS001G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082E0LogP1_exact : (q11EdgeS001G027082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082E0LogP1 := by
  have hBridge1 : q11EdgeS001G027082E0LogP1 = N3.frac (93778519994865815031169) (3582655756845691914587521) := rfl
  have hBridge2 : q11EdgeS001G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt4 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge8 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge10 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93778519994865815031169 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1 * 3582655756845691914587521 := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogP0 * (q11EdgeS001G027082E0LogY ^ 2)) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93778519994865815031169 : Int) * 3582655756845691914587521 = (93778519994865815031169 : Int) * 3582655756845691914587521 := rfl
  have hBridge19 : (q11EdgeS001G027082E0LogP0 * (q11EdgeS001G027082E0LogY ^ 2)) = q11EdgeS001G027082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 0 q11EdgeS001G027082E0LogP0 q11EdgeS001G027082E0LogP1 q11EdgeS001G027082E0LogP0_exact hBridge19
theorem q11EdgeS001G027082E0LogP2_exact : (q11EdgeS001G027082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082E0LogP2 := by
  have hBridge1 : q11EdgeS001G027082E0LogP2 = N3.frac (8794410812427447464459925235054170176441506561) (12835422272059577547914479767240458914355568925441) := rfl
  have hBridge2 : q11EdgeS001G027082E0LogP1 = N3.frac (93778519994865815031169) (3582655756845691914587521) := rfl
  have hBridge3 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt4 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge8 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge10 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge9.trans hBridge8
  have hInt11 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12835422272059577547914479767240458914355568925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93778519994865815031169 : Int) * (93778519994865815031169 : Int) * (12835422272059577547914479767240458914355568925441 : Int) = (8794410812427447464459925235054170176441506561 : Int) * 3582655756845691914587521 * 3582655756845691914587521 := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogP1 * (q11EdgeS001G027082E0LogY ^ 2)) = N3.frac (8794410812427447464459925235054170176441506561) (12835422272059577547914479767240458914355568925441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12835422272059577547914479767240458914355568925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12835422272059577547914479767240458914355568925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8794410812427447464459925235054170176441506561 : Int) * 12835422272059577547914479767240458914355568925441 = (8794410812427447464459925235054170176441506561 : Int) * 12835422272059577547914479767240458914355568925441 := rfl
  have hBridge19 : (q11EdgeS001G027082E0LogP1 * (q11EdgeS001G027082E0LogY ^ 2)) = q11EdgeS001G027082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 1 q11EdgeS001G027082E0LogP1 q11EdgeS001G027082E0LogP2 q11EdgeS001G027082E0LogP1_exact hBridge19
theorem q11EdgeS001G027082E0LogP3_exact : (q11EdgeS001G027082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082E0LogP3 := by
  have hBridge1 : q11EdgeS001G027082E0LogP3 = N3.frac (824726830216291498791914564106265127751638166804939813866617532999809) (45984899494539656312761549721079508528797611306234538311332220794718021761) := rfl
  have hBridge2 : q11EdgeS001G027082E0LogP2 = N3.frac (8794410812427447464459925235054170176441506561) (12835422272059577547914479767240458914355568925441) := rfl
  have hBridge3 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt4 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge8 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge10 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge9.trans hBridge8
  have hInt11 : (12835422272059577547914479767240458914355568925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45984899494539656312761549721079508528797611306234538311332220794718021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8794410812427447464459925235054170176441506561 : Int) * (93778519994865815031169 : Int) * (45984899494539656312761549721079508528797611306234538311332220794718021761 : Int) = (824726830216291498791914564106265127751638166804939813866617532999809 : Int) * 12835422272059577547914479767240458914355568925441 * 3582655756845691914587521 := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogP2 * (q11EdgeS001G027082E0LogY ^ 2)) = N3.frac (824726830216291498791914564106265127751638166804939813866617532999809) (45984899494539656312761549721079508528797611306234538311332220794718021761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45984899494539656312761549721079508528797611306234538311332220794718021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45984899494539656312761549721079508528797611306234538311332220794718021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (824726830216291498791914564106265127751638166804939813866617532999809 : Int) * 45984899494539656312761549721079508528797611306234538311332220794718021761 = (824726830216291498791914564106265127751638166804939813866617532999809 : Int) * 45984899494539656312761549721079508528797611306234538311332220794718021761 := rfl
  have hBridge19 : (q11EdgeS001G027082E0LogP2 * (q11EdgeS001G027082E0LogY ^ 2)) = q11EdgeS001G027082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 2 q11EdgeS001G027082E0LogP2 q11EdgeS001G027082E0LogP3 q11EdgeS001G027082E0LogP2_exact hBridge19
theorem q11EdgeS001G027082E0LogP4_exact : (q11EdgeS001G027082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082E0LogP4 := by
  have hBridge1 : q11EdgeS001G027082E0LogP4 = N3.frac (77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721) (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481) := rfl
  have hBridge2 : q11EdgeS001G027082E0LogP3 = N3.frac (824726830216291498791914564106265127751638166804939813866617532999809) (45984899494539656312761549721079508528797611306234538311332220794718021761) := rfl
  have hBridge3 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt4 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge8 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge10 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge9.trans hBridge8
  have hInt11 : (45984899494539656312761549721079508528797611306234538311332220794718021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824726830216291498791914564106265127751638166804939813866617532999809 : Int) * (93778519994865815031169 : Int) * (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 : Int) = (77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721 : Int) * 45984899494539656312761549721079508528797611306234538311332220794718021761 * 3582655756845691914587521 := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogP3 * (q11EdgeS001G027082E0LogY ^ 2)) = N3.frac (77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721) (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721 : Int) * 164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 = (77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721 : Int) * 164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 := rfl
  have hBridge19 : (q11EdgeS001G027082E0LogP3 * (q11EdgeS001G027082E0LogY ^ 2)) = q11EdgeS001G027082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 3 q11EdgeS001G027082E0LogP3 q11EdgeS001G027082E0LogP4 q11EdgeS001G027082E0LogP3_exact hBridge19
theorem q11EdgeS001G027082E0LogP5_exact : (q11EdgeS001G027082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082E0LogP5 := by
  have hBridge1 : q11EdgeS001G027082E0LogP5 = N3.frac (7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849) (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601) := rfl
  have hBridge2 : q11EdgeS001G027082E0LogP4 = N3.frac (77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721) (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481) := rfl
  have hBridge3 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt4 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge8 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge10 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge9.trans hBridge8
  have hInt11 : (164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77341661537740796550199415790617290257688815082183017798940259753659637622423977515406046721 : Int) * (93778519994865815031169 : Int) * (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 : Int) = (7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849 : Int) * 164748064902083047954828870995678626790103728072908377321642129088126510935947808922887267417044481 * 3582655756845691914587521 := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogP4 * (q11EdgeS001G027082E0LogY ^ 2)) = N3.frac (7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849) (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849 : Int) * 590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 = (7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849 : Int) * 590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 := rfl
  have hBridge19 : (q11EdgeS001G027082E0LogP4 * (q11EdgeS001G027082E0LogY ^ 2)) = q11EdgeS001G027082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 4 q11EdgeS001G027082E0LogP4 q11EdgeS001G027082E0LogP5 q11EdgeS001G027082E0LogP4_exact hBridge19
theorem q11EdgeS001G027082E0LogP6_exact : (q11EdgeS001G027082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082E0LogP6 := by
  have hBridge1 : q11EdgeS001G027082E0LogP6 = N3.frac (680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481) (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121) := rfl
  have hBridge2 : q11EdgeS001G027082E0LogP5 = N3.frac (7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849) (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601) := rfl
  have hBridge3 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hInt4 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge8 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge10 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge9.trans hBridge8
  have hInt11 : (590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7252986552953169647967323434642476666888690857356880049297459988172275784219065373583388656599630881193433685246849 : Int) * (93778519994865815031169 : Int) * (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 : Int) = (680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481 : Int) * 590235603150635514577023465918859231268004481952730586214862986734568404184831653984719038514487466597016469600156024521601 * 3582655756845691914587521 := rfl
  have hBridge15 : (q11EdgeS001G027082E0LogP5 * (q11EdgeS001G027082E0LogY ^ 2)) = N3.frac (680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481) (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481 : Int) * 2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 = (680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481 : Int) * 2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 := rfl
  have hBridge19 : (q11EdgeS001G027082E0LogP5 * (q11EdgeS001G027082E0LogY ^ 2)) = q11EdgeS001G027082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0LogY ^ 2) 5 q11EdgeS001G027082E0LogP5 q11EdgeS001G027082E0LogP6 q11EdgeS001G027082E0LogP5_exact hBridge19
def q11EdgeS001G027082E0LogPositive : QI := ⟨((1927438323633 : Rat) / 1099511627776), ((1927438323871 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082E0LogPositive_exact : logPos q11EdgeS001G027082E0LogArgument q11EdgeS001G027082E0LogK = q11EdgeS001G027082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082E0LogArgument q11EdgeS001G027082E0LogK q11EdgeS001G027082E0LogDown q11EdgeS001G027082E0LogUp q11EdgeS001G027082E0LogY q11EdgeS001G027082E0LogH0 q11EdgeS001G027082E0LogP6 q11EdgeS001G027082E0LogPositive
    q11EdgeS001G027082E0LogDown_exact q11EdgeS001G027082E0LogUp_exact q11EdgeS001G027082E0LogY_exact q11EdgeS001G027082E0LogH0_exact q11EdgeS001G027082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E0LogDown = N3.frac (793278840513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082E0LogUp = N3.frac (396639420257) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082E0LogY = N3.frac (-306232787263) (1892790468289) := rfl
  have hBridge7 : q11EdgeS001G027082E0LogH0 = N3.frac (294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484) (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495) := rfl
  have hBridge8 : q11EdgeS001G027082E0LogP6 = N3.frac (680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481) (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793278840513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793278840512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892790468289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892790468288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306232787263 : Int) * 1 < (0 : Int) * 1892790468289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306232787262 rfl
  have hBridge16 : q11EdgeS001G027082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082E0LogY) = N3.frac (306232787263) (1892790468289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306232787263) (1892790468289))
  have hInt18 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306232787263 : Int) * (294756646187137771743566940522800900005551939461924246354916512130977109189995393591550999342534103641659745645913546840530484 : Int) * (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 : Int) = (-90264149326181121341219587485918662012305122596140502422626751453531471870902581613671390695877299027818782472615733714905957492838425292 : Int) * 1892790468289 * 292166623559564579715626615629835319477662218566601640176357178433611360071491668722435924064671295965523152452077232138192495 := rfl
  have hBridge22 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0) = N3.frac (-90264149326181121341219587485918662012305122596140502422626751453531471870902581613671390695877299027818782472615733714905957492838425292) (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90264149326181121341219587485918662012305122596140502422626751453531471870902581613671390695877299027818782472615733714905957492838425292 : Int) * (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 : Int) = (-180528298652362242682439174971837324024610245192281004845253502907062943741805163227342781391754598055637564945231467429811914985676850584 : Int) * 1 * 553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) = N3.frac (-180528298652362242682439174971837324024610245192281004845253502907062943741805163227342781391754598055637564945231467429811914985676850584) (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4002515509965817443192832723666609731147116494496717850063475509037277765756366457526757269356714632775942787906407282702550196070217081854802161466853732011969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306232787263 : Int) * (680174344478611704355991068622036423244558053408840764801417609587067842723081561142038186563954434923952709882389119494109041102394036481 : Int) * (4002515509965817443192832723666609731147116494496717850063475509037277765756366457526757269356714632775942787906407282702550196070217081854802161466853732011969 : Int) = (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503 : Int) * 1892790468289 * 2114610981522913538643576215958953257331692671609469806336925580399692858671377893567630253997913460207971523822310115478615445297612951717269541121 := rfl
  have hBridge32 : ((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) = N3.frac (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503) (4002515509965817443192832723666609731147116494496717850063475509037277765756366457526757269356714632775942787906407282702550196070217081854802161466853732011969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892790468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306232787263 : Int) * (-306232787263 : Int) * (3582655756845691914587521 : Int) = (93778519994865815031169 : Int) * 1892790468289 * 1892790468289 := rfl
  have hBridge37 : (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) = N3.frac (93778519994865815031169) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082E0LogY ^ 2) = (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogY) := pow_two q11EdgeS001G027082E0LogY
  have hBridge39 : (q11EdgeS001G027082E0LogY ^ 2) = N3.frac (93778519994865815031169) (3582655756845691914587521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3582655756845691914587521 - (93778519994865815031169 : Int) * 1) * (3582655756845691914587521 : Int) = (3488877236850826099556352 : Int) * 1 * 3582655756845691914587521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2)) = N3.frac (3488877236850826099556352) (3582655756845691914587521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4002515509965817443192832723666609731147116494496717850063475509037277765756366457526757269356714632775942787906407282702550196070217081854802161466853732011969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3582655756845691914587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3897746867300700621558733754068320662766469854573916677639218442991464643674307119264253374091575102559466482436232845152012059683731121656845272045237229846528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3488877236850826099556352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503 : Int) * 3582655756845691914587521 * (3897746867300700621558733754068320662766469854573916677639218442991464643674307119264253374091575102559466482436232845152012059683731121656845272045237229846528 : Int) = (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503 : Int) * 4002515509965817443192832723666609731147116494496717850063475509037277765756366457526757269356714632775942787906407282702550196070217081854802161466853732011969 * (3488877236850826099556352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))) = N3.frac (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503) (3897746867300700621558733754068320662766469854573916677639218442991464643674307119264253374091575102559466482436232845152012059683731121656845272045237229846528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3897746867300700621558733754068320662766469854573916677639218442991464643674307119264253374091575102559466482436232845152012059683731121656845272045237229846528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503 : Int) * (1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 : Int) = (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503 : Int) * 1 * 3897746867300700621558733754068320662766469854573916677639218442991464643674307119264253374091575102559466482436232845152012059683731121656845272045237229846528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2)))) = N3.frac (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503) (1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G027082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G027082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G027082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396639420257 : Int) * 1099511627776 - (793278840513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G027082E0LogUp - q11EdgeS001G027082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793278840513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793278840513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793278840513 : Int) = (1 : Int) * 1099511627776 * (793278840513 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082E0LogUp - q11EdgeS001G027082E0LogDown) / q11EdgeS001G027082E0LogDown) = N3.frac (1) (793278840513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-180528298652362242682439174971837324024610245192281004845253502907062943741805163227342781391754598055637564945231467429811914985676850584 : Int) * 1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 - (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503 : Int) * 553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055) * (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) = (-104973511996973843800621283924764666845839547794645447895669242828530129349470707824797912739952290082166312354282911309167981883880033619527118736841825632032923 : Int) * 553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 * 1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) = N3.frac (-104973511996973843800621283924764666845839547794645447895669242828530129349470707824797912739952290082166312354282911309167981883880033619527118736841825632032923) (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-104973511996973843800621283924764666845839547794645447895669242828530129349470707824797912739952290082166312354282911309167981883880033619527118736841825632032923 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560) * (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 : Int) = (53758646991297868467809115692915251880515361056362425561050969021998759451143790179093674117076248514686298723616818580820846346409051655200696752628797869299863789268394653781 : Int) * 321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) + ((q11EdgeS001G027082E0LogK : Rat) * L2.lo)) = N3.frac (53758646991297868467809115692915251880515361056362425561050969021998759451143790179093674117076248514686298723616818580820846346409051655200696752628797869299863789268394653781) (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-180528298652362242682439174971837324024610245192281004845253502907062943741805163227342781391754598055637564945231467429811914985676850584 : Int) * 1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 + (208291685334469176713630063336860114553288174592002925890874737277498535956565778333007707312261763414092187788486024980225380165634355973685934141503 : Int) * 553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055) * (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) = (-104973511928237587640246455609266745944675709992060350280308277284541466047896190959131205890059746669119930427632489338967593640405658164867781265525467365336933 : Int) * 553010200225724220924878372249068201034076193555640588844722580313481977727148912159901547071165626611439084128638802849644333373075291055 * 1948873433650350310779366877034160331383234927286958338819609221495732321837153559632126687045787551279733241218116422576006029841865560828422636022618614923264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) = N3.frac (-104973511928237587640246455609266745944675709992060350280308277284541466047896190959131205890059746669119930427632489338967593640405658164867781265525467365336933) (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793278840513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-104973511928237587640246455609266745944675709992060350280308277284541466047896190959131205890059746669119930427632489338967593640405658164867781265525467365336933 : Int) * 793278840513 + (1 : Int) * 321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560) * (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) = (-104973511927832226876628510462081690971818116496181538865627762334496748666837777984671727705262092675775851758679661065332829469272079239287991656219542017107813 : Int) * 321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 * 793278840513 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) + ((q11EdgeS001G027082E0LogUp - q11EdgeS001G027082E0LogDown) / q11EdgeS001G027082E0LogDown)) = N3.frac (-104973511927832226876628510462081690971818116496181538865627762334496748666837777984671727705262092675775851758679661065332829469272079239287991656219542017107813) (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-104973511927832226876628510462081690971818116496181538865627762334496748666837777984671727705262092675775851758679661065332829469272079239287991656219542017107813 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560) * (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 : Int) = (53758646997891726893422277334259312709473607087417477211487006255641378113057531901655183491122534946800743771538086574911748710091886472077513508438010274269573109797492803499 : Int) * 321564116552307801278595534710636454678233763002348125905235521546795833103130337339300903362554945961155984800989209725040994923907817536689734943732071462338560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) + ((q11EdgeS001G027082E0LogUp - q11EdgeS001G027082E0LogDown) / q11EdgeS001G027082E0LogDown)) + ((q11EdgeS001G027082E0LogK : Rat) * L2.hi)) = N3.frac (53758646997891726893422277334259312709473607087417477211487006255641378113057531901655183491122534946800743771538086574911748710091886472077513508438010274269573109797492803499) (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927438323633 : Int) * 30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 ≤ (53758646991297868467809115692915251880515361056362425561050969021998759451143790179093674117076248514686298723616818580820846346409051655200696752628797869299863789268394653781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23658925091594602385263778830563673704841367521279440335313409362620507833809910562869350609536607001369300555414439137112058613365133930628347973023535145572045929123263021056 rfl
  have hInt115 : (53758646991297868467809115692915251880515361056362425561050969021998759451143790179093674117076248514686298723616818580820846346409051655200696752628797869299863789268394653781 : Int) * 1099511627776 < ((1927438323633 : Int)+1) * 30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7007818811785581910256577796961317776771196851960851823312719935284063041656468349036024238119161007926733761696500816219029922316382481790945902072983510427954070876736978943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) + ((q11EdgeS001G027082E0LogK : Rat) * L2.lo))) = N3.frac (1927438323633) 1099511627776 := root129_rdn_cert (1927438323633 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927438323871 : Int)-1) * 30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 < (53758646997891726893422277334259312709473607087417477211487006255641378113057531901655183491122534946800743771538086574911748710091886472077513508438010274269573109797492803499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5664630860910891510951480624981704505894897902012837674260440567250387024729464582410754257216384961024864672940077403243731351201411844314335059925420662079686098831198388223 rfl
  have hInt119 : (53758646997891726893422277334259312709473607087417477211487006255641378113057531901655183491122534946800743771538086574911748710091886472077513508438010274269573109797492803499 : Int) * 1099511627776 ≤ (1927438323871 : Int) * 30666743903380184295520356627524991481612564373240292158626129297904570875466378911905374847655768009296034317110939953331088535681516412419293875096518656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25002113042469292784568876002543286975717666471227454484365688730654183850736914329494620590439383048271169644170862550087357184480104568104958815171097993920313901168801611776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) + ((q11EdgeS001G027082E0LogUp - q11EdgeS001G027082E0LogDown) / q11EdgeS001G027082E0LogDown)) + ((q11EdgeS001G027082E0LogK : Rat) * L2.hi))) = N3.frac (1927438323871) 1099511627776 := root129_rup_cert (1927438323871 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082E0LogPositive.lo = N3.frac (1927438323633) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G027082E0LogPositive.hi = N3.frac (1927438323871) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927438323633 : Int) * 1099511627776 = (1927438323633 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) + ((q11EdgeS001G027082E0LogK : Rat) * L2.lo))) = q11EdgeS001G027082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927438323871 : Int) * 1099511627776 = (1927438323871 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082E0LogY * q11EdgeS001G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082E0LogY) * q11EdgeS001G027082E0LogP6) / ((1 : Rat) - (q11EdgeS001G027082E0LogY ^ 2))))) + ((q11EdgeS001G027082E0LogUp - q11EdgeS001G027082E0LogDown) / q11EdgeS001G027082E0LogDown)) + ((q11EdgeS001G027082E0LogK : Rat) * L2.hi))) = q11EdgeS001G027082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082E0LogValue : QI := ⟨((1927438323633 : Rat) / 1099511627776), ((1927438323871 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082E0LogValue_exact : logI q11EdgeS001G027082E0LogArgument = q11EdgeS001G027082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082E0LogArgument q11EdgeS001G027082E0LogK q11EdgeS001G027082E0LogPositive q11EdgeS001G027082E0LogValue q11EdgeS001G027082E0LogK_exact q11EdgeS001G027082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E0LogArgument = N3.frac (566689564439997065180932244670542964479441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (566689564439997065180932244670542964479441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566689564439997065180932244670542964479440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082E0LogPositive.lo = N3.frac (1927438323633) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082E0LogPositive.hi = N3.frac (1927438323871) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082E0LogValue.lo = N3.frac (1927438323633) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082E0LogValue.hi = N3.frac (1927438323871) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1927438323633 : Int) * 1099511627776 = (1927438323633 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082E0LogPositive.lo = q11EdgeS001G027082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1927438323871 : Int) * 1099511627776 = (1927438323871 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082E0LogPositive.hi = q11EdgeS001G027082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082E0AtanMagnitude : Rat := ((751873967119392406729 : Rat) / 37082367887500000000)
def q11EdgeS001G027082E0AtanReduced : Rat := ((37082367887500000000 : Rat) / 751873967119392406729)
def q11EdgeS001G027082E0AtanRatio : Rat := ((37082367887500000000 : Rat) / 751873967119392406729)
def q11EdgeS001G027082E0AtanDown : Rat := ((54227831339 : Rat) / 1099511627776)
def q11EdgeS001G027082E0AtanUp : Rat := ((13556957835 : Rat) / 274877906944)
def q11EdgeS001G027082E0AtanIndex : Nat := 0
theorem q11EdgeS001G027082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082E0AtanArgument = q11EdgeS001G027082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082E0AtanArgument = N3.frac (751873967119392406729) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (751873967119392406729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751873967119392406729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082E0AtanMagnitude = N3.frac (751873967119392406729) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751873967119392406729 : Int) * 37082367887500000000 = (751873967119392406729 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082E0AtanArgument = q11EdgeS001G027082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082E0AtanMagnitude = q11EdgeS001G027082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G027082E0AtanMagnitude = N3.frac (751873967119392406729) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (751873967119392406729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714791599231892406728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (751873967119392406729 : Int) = (37082367887500000000 : Int) * 1 * (751873967119392406729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082E0AtanMagnitude) = N3.frac (37082367887500000000) (751873967119392406729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082E0AtanReduced = N3.frac (37082367887500000000) (751873967119392406729) := rfl
  have hInt14 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 751873967119392406729 = (37082367887500000000 : Int) * 751873967119392406729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082E0AtanMagnitude) = q11EdgeS001G027082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082E0AtanIndex_exact : atIdx q11EdgeS001G027082E0AtanReduced = q11EdgeS001G027082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G027082E0AtanReduced = N3.frac (37082367887500000000) (751873967119392406729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751873967119392406729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751873967119392406728 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 751873967119392406729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455215024019392406728 rfl
  have hBridge13 : q11EdgeS001G027082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082E0AtanIndex]
theorem q11EdgeS001G027082E0AtanRatio_exact : (q11EdgeS001G027082E0AtanReduced - (q11EdgeS001G027082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082E0AtanReduced * ((q11EdgeS001G027082E0AtanIndex : Rat) / 4)) = q11EdgeS001G027082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G027082E0AtanReduced = N3.frac (37082367887500000000) (751873967119392406729) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 751873967119392406729) * (751873967119392406729 : Int) = (37082367887500000000 : Int) * 751873967119392406729 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082E0AtanReduced - ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (751873967119392406729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751873967119392406729 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082E0AtanReduced * ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082E0AtanReduced * ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (751873967119392406729 : Int) = (37082367887500000000 : Int) * 751873967119392406729 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082E0AtanReduced - ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082E0AtanReduced * ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (751873967119392406729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082E0AtanRatio = N3.frac (37082367887500000000) (751873967119392406729) := rfl
  have hInt35 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751873967119392406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 751873967119392406729 = (37082367887500000000 : Int) * 751873967119392406729 := rfl
  have hBridge38 : ((q11EdgeS001G027082E0AtanReduced - ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082E0AtanReduced * ((q11EdgeS001G027082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082E0AtanDown_exact : rdn q11EdgeS001G027082E0AtanRatio = q11EdgeS001G027082E0AtanDown := by
  have hBridge1 : q11EdgeS001G027082E0AtanRatio = N3.frac (37082367887500000000) (751873967119392406729) := rfl
  have hInt2 : 0 < (751873967119392406729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54227831339 : Int) * 751873967119392406729 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638352334942499319869 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((54227831339 : Int)+1) * 751873967119392406729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113521632176893086859 rfl
  have hBridge5 : (rdn q11EdgeS001G027082E0AtanRatio) = N3.frac (54227831339) 1099511627776 := root129_rdn_cert (54227831339 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54227831339 : Int) * 1099511627776 = (54227831339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082E0AtanRatio) = q11EdgeS001G027082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082E0AtanUp_exact : rup q11EdgeS001G027082E0AtanRatio = q11EdgeS001G027082E0AtanUp := by
  have hBridge1 : q11EdgeS001G027082E0AtanRatio = N3.frac (37082367887500000000) (751873967119392406729) := rfl
  have hInt2 : 0 < (751873967119392406729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54227831340 : Int)-1) * 751873967119392406729 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638352334942499319868 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (54227831340 : Int) * 751873967119392406729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113521632176893086860 rfl
  have hBridge5 : (rup q11EdgeS001G027082E0AtanRatio) = N3.frac (54227831340) 1099511627776 := root129_rup_cert (54227831340 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082E0AtanUp = N3.frac (13556957835) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54227831340 : Int) * 274877906944 = (13556957835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082E0AtanRatio) = q11EdgeS001G027082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082E0AtanH0 : Rat := ((812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G027082E0AtanH1 : Rat := ((223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G027082E0AtanH2 : Rat := ((111118330326571419246925483610419764829129092622770159098601683914340573063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G027082E0AtanH3 : Rat := ((13128679003312540995820202490995484907661092010765 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G027082E0AtanH4 : Rat := ((1206519826957758331542877 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G027082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082E0AtanP1 : Rat := ((2940657691731030532921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082E0AtanP2 : Rat := ((8647467659936872599514340330884761264792241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082E0AtanP3 : Rat := ((25429242288188699876109772536448808865878641516614460932575865961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082E0AtanP4 : Rat := ((74778696929654091291684764503811421312851277290523151744000437730435825993732893802081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082E0AtanP5 : Rat := ((219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082E0AtanP6 : Rat := ((646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082E0AtanH6_exact : hsum (-q11EdgeS001G027082E0AtanDown ^ 2) 6 0 = q11EdgeS001G027082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge8 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (-2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082E0AtanH5_exact : hsum (-q11EdgeS001G027082E0AtanDown ^ 2) 5 1 = q11EdgeS001G027082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge8 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (-2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2940657691731030532921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH6)) = q11EdgeS001G027082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E0AtanDown ^ 2) 5 0 q11EdgeS001G027082E0AtanH6 q11EdgeS001G027082E0AtanH5 q11EdgeS001G027082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63d5c8b8196a3b4f : q11EdgeS001G027082E0AtanH4 = N3.frac (1206519826957758331542877) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanH4_exact : hsum (-q11EdgeS001G027082E0AtanDown ^ 2) 4 2 = q11EdgeS001G027082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge8 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (-2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E0AtanH4 = N3.frac (1206519826957758331542877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63d5c8b8196a3b4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2940657691731030532921 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-267332517430093684811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH5) = N3.frac (-267332517430093684811) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-267332517430093684811 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206519826957758331542877 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH5)) = N3.frac (1206519826957758331542877) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206519826957758331542877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206519826957758331542877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH5)) = q11EdgeS001G027082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E0AtanDown ^ 2) 4 1 q11EdgeS001G027082E0AtanH5 q11EdgeS001G027082E0AtanH4 q11EdgeS001G027082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fc0e500c513c84a5 : q11EdgeS001G027082E0AtanH3 = N3.frac (13128679003312540995820202490995484907661092010765) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanH3_exact : hsum (-q11EdgeS001G027082E0AtanDown ^ 2) 3 3 = q11EdgeS001G027082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge8 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (-2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E0AtanH3 = N3.frac (13128679003312540995820202490995484907661092010765) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc0e500c513c84a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E0AtanH4 = N3.frac (1206519826957758331542877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63d5c8b8196a3b4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2940657691731030532921 : Int) * (1206519826957758331542877 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-3547961809369324001851571921580324177471553717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH4) = N3.frac (-3547961809369324001851571921580324177471553717) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-3547961809369324001851571921580324177471553717 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13128679003312540995820202490995484907661092010765 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH4)) = N3.frac (13128679003312540995820202490995484907661092010765) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13128679003312540995820202490995484907661092010765 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13128679003312540995820202490995484907661092010765 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH4)) = q11EdgeS001G027082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E0AtanDown ^ 2) 3 2 q11EdgeS001G027082E0AtanH4 q11EdgeS001G027082E0AtanH3 q11EdgeS001G027082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4365181d84d5bc10 : q11EdgeS001G027082E0AtanH2 = N3.frac (111118330326571419246925483610419764829129092622770159098601683914340573063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanH2_exact : hsum (-q11EdgeS001G027082E0AtanDown ^ 2) 2 4 = q11EdgeS001G027082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge8 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (-2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E0AtanH2 = N3.frac (111118330326571419246925483610419764829129092622770159098601683914340573063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4365181d84d5bc10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E0AtanH3 = N3.frac (13128679003312540995820202490995484907661092010765) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc0e500c513c84a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2940657691731030532921 : Int) * (13128679003312540995820202490995484907661092010765 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-38606950893358703364451787276820333600478576078767052611901353418894565 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH3) = N3.frac (-38606950893358703364451787276820333600478576078767052611901353418894565) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-38606950893358703364451787276820333600478576078767052611901353418894565 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111118330326571419246925483610419764829129092622770159098601683914340573063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH3)) = N3.frac (111118330326571419246925483610419764829129092622770159098601683914340573063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111118330326571419246925483610419764829129092622770159098601683914340573063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111118330326571419246925483610419764829129092622770159098601683914340573063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH3)) = q11EdgeS001G027082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E0AtanDown ^ 2) 2 3 q11EdgeS001G027082E0AtanH3 q11EdgeS001G027082E0AtanH2 q11EdgeS001G027082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93cbe1f5812e8574 : q11EdgeS001G027082E0AtanH1 = N3.frac (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanH1_exact : hsum (-q11EdgeS001G027082E0AtanDown ^ 2) 1 5 = q11EdgeS001G027082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge8 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (-2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E0AtanH1 = N3.frac (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93cbe1f5812e8574
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E0AtanH2 = N3.frac (111118330326571419246925483610419764829129092622770159098601683914340573063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4365181d84d5bc10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2940657691731030532921 : Int) * (111118330326571419246925483610419764829129092622770159098601683914340573063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-326760972767141677905182072061722581957690578884550163162925508173403337348866759973537427307023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH2) = N3.frac (-326760972767141677905182072061722581957690578884550163162925508173403337348866759973537427307023) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-326760972767141677905182072061722581957690578884550163162925508173403337348866759973537427307023 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH2)) = N3.frac (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH2)) = q11EdgeS001G027082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E0AtanDown ^ 2) 1 4 q11EdgeS001G027082E0AtanH2 q11EdgeS001G027082E0AtanH1 q11EdgeS001G027082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8bc9c115077e16f9 : q11EdgeS001G027082E0AtanH0 = N3.frac (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanH0_exact : hsum (-q11EdgeS001G027082E0AtanDown ^ 2) 0 6 = q11EdgeS001G027082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge8 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (-2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082E0AtanH0 = N3.frac (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bc9c115077e16f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082E0AtanH1 = N3.frac (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93cbe1f5812e8574
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2940657691731030532921 : Int) * (223951877798928416973572097075741249451326284268563990681276443313159667869618390992437481701033457 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-658565812027026661507799040151698426823286839272310461161650975521092495043541465602046896512919916304049460667160937897 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH1) = N3.frac (-658565812027026661507799040151698426823286839272310461161650975521092495043541465602046896512919916304049460667160937897) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-658565812027026661507799040151698426823286839272310461161650975521092495043541465602046896512919916304049460667160937897 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH1)) = N3.frac (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082E0AtanDown ^ 2)) * q11EdgeS001G027082E0AtanH1)) = q11EdgeS001G027082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082E0AtanDown ^ 2) 0 5 q11EdgeS001G027082E0AtanH1 q11EdgeS001G027082E0AtanH0 q11EdgeS001G027082E0AtanH1_exact hBridge33
theorem q11EdgeS001G027082E0AtanP0_exact : (q11EdgeS001G027082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c9d45e146defdce : q11EdgeS001G027082E0AtanP1 = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanP1_exact : (q11EdgeS001G027082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G027082E0AtanP1 = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c9d45e146defdce
  have hBridge2 : q11EdgeS001G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge10 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2940657691731030532921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0AtanP0 * (q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2940657691731030532921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2940657691731030532921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E0AtanP0 * (q11EdgeS001G027082E0AtanDown ^ 2)) = q11EdgeS001G027082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0AtanDown ^ 2) 0 q11EdgeS001G027082E0AtanP0 q11EdgeS001G027082E0AtanP1 q11EdgeS001G027082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b620a2f1973d36da : q11EdgeS001G027082E0AtanP2 = N3.frac (8647467659936872599514340330884761264792241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanP2_exact : (q11EdgeS001G027082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G027082E0AtanP2 = N3.frac (8647467659936872599514340330884761264792241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b620a2f1973d36da
  have hBridge2 : q11EdgeS001G027082E0AtanP1 = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c9d45e146defdce
  have hBridge3 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge10 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2940657691731030532921 : Int) * (2940657691731030532921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8647467659936872599514340330884761264792241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0AtanP1 * (q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (8647467659936872599514340330884761264792241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8647467659936872599514340330884761264792241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8647467659936872599514340330884761264792241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E0AtanP1 * (q11EdgeS001G027082E0AtanDown ^ 2)) = q11EdgeS001G027082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0AtanDown ^ 2) 1 q11EdgeS001G027082E0AtanP1 q11EdgeS001G027082E0AtanP2 q11EdgeS001G027082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7bcf38c47750221 : q11EdgeS001G027082E0AtanP3 = N3.frac (25429242288188699876109772536448808865878641516614460932575865961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanP3_exact : (q11EdgeS001G027082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G027082E0AtanP3 = N3.frac (25429242288188699876109772536448808865878641516614460932575865961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7bcf38c47750221
  have hBridge2 : q11EdgeS001G027082E0AtanP2 = N3.frac (8647467659936872599514340330884761264792241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b620a2f1973d36da
  have hBridge3 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge10 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8647467659936872599514340330884761264792241 : Int) * (2940657691731030532921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (25429242288188699876109772536448808865878641516614460932575865961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0AtanP2 * (q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (25429242288188699876109772536448808865878641516614460932575865961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25429242288188699876109772536448808865878641516614460932575865961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (25429242288188699876109772536448808865878641516614460932575865961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E0AtanP2 * (q11EdgeS001G027082E0AtanDown ^ 2)) = q11EdgeS001G027082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0AtanDown ^ 2) 2 q11EdgeS001G027082E0AtanP2 q11EdgeS001G027082E0AtanP3 q11EdgeS001G027082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c40cb75f0d31f1b : q11EdgeS001G027082E0AtanP4 = N3.frac (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanP4_exact : (q11EdgeS001G027082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G027082E0AtanP4 = N3.frac (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c40cb75f0d31f1b
  have hBridge2 : q11EdgeS001G027082E0AtanP3 = N3.frac (25429242288188699876109772536448808865878641516614460932575865961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7bcf38c47750221
  have hBridge3 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge10 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25429242288188699876109772536448808865878641516614460932575865961 : Int) * (2940657691731030532921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0AtanP3 * (q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E0AtanP3 * (q11EdgeS001G027082E0AtanDown ^ 2)) = q11EdgeS001G027082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0AtanDown ^ 2) 3 q11EdgeS001G027082E0AtanP3 q11EdgeS001G027082E0AtanP4 q11EdgeS001G027082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ba1bf3b8a312839 : q11EdgeS001G027082E0AtanP5 = N3.frac (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanP5_exact : (q11EdgeS001G027082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G027082E0AtanP5 = N3.frac (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ba1bf3b8a312839
  have hBridge2 : q11EdgeS001G027082E0AtanP4 = N3.frac (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c40cb75f0d31f1b
  have hBridge3 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge10 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74778696929654091291684764503811421312851277290523151744000437730435825993732893802081 : Int) * (2940657691731030532921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0AtanP4 * (q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E0AtanP4 * (q11EdgeS001G027082E0AtanDown ^ 2)) = q11EdgeS001G027082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0AtanDown ^ 2) 4 q11EdgeS001G027082E0AtanP4 q11EdgeS001G027082E0AtanP5 q11EdgeS001G027082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f608dc5ef42eff98 : q11EdgeS001G027082E0AtanP6 = N3.frac (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanP6_exact : (q11EdgeS001G027082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G027082E0AtanP6 = N3.frac (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f608dc5ef42eff98
  have hBridge2 : q11EdgeS001G027082E0AtanP5 = N3.frac (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ba1bf3b8a312839
  have hBridge3 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54227831339 : Int) * (54227831339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2940657691731030532921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082E0AtanDown ^ 2) = (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanDown) := pow_two q11EdgeS001G027082E0AtanDown
  have hBridge10 : (q11EdgeS001G027082E0AtanDown ^ 2) = N3.frac (2940657691731030532921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219898550303810900194131903890805153548435073161570674293261634881677887048946129576565106217233771328808601 : Int) * (2940657691731030532921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082E0AtanP5 * (q11EdgeS001G027082E0AtanDown ^ 2)) = N3.frac (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082E0AtanP5 * (q11EdgeS001G027082E0AtanDown ^ 2)) = q11EdgeS001G027082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082E0AtanDown ^ 2) 5 q11EdgeS001G027082E0AtanP5 q11EdgeS001G027082E0AtanP6 q11EdgeS001G027082E0AtanP5_exact hBridge19
def q11EdgeS001G027082E0AtanSeries : QI := ⟨((692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Rat) / (4095 * 2 ^ 520)), ((692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G027082E0AtanShifted : QI := ⟨((692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Rat) / (4095 * 2 ^ 520)), ((692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G027082E0AtanPositive : QI := ⟨((407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187 : Rat) / (78105926513671875 * 2 ^ 520)), ((407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G027082E0AtanValue : QI := ⟨((1672924899699 : Rat) / 1099511627776), ((1672924899701 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_700680574e3a3345 : q11EdgeS001G027082E0AtanSeries.lo = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf7e37a9920a7c66 : q11EdgeS001G027082E0AtanSeries.hi = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanSeries_exact : atser q11EdgeS001G027082E0AtanRatio = q11EdgeS001G027082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082E0AtanRatio q11EdgeS001G027082E0AtanDown q11EdgeS001G027082E0AtanUp q11EdgeS001G027082E0AtanH0 q11EdgeS001G027082E0AtanP6 q11EdgeS001G027082E0AtanSeries
    q11EdgeS001G027082E0AtanDown_exact q11EdgeS001G027082E0AtanUp_exact q11EdgeS001G027082E0AtanH0_exact q11EdgeS001G027082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E0AtanDown = N3.frac (54227831339) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082E0AtanUp = N3.frac (13556957835) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G027082E0AtanH0 = N3.frac (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bc9c115077e16f9
  have hBridge7 : q11EdgeS001G027082E0AtanP6 = N3.frac (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f608dc5ef42eff98
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54227831339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54227831339 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (54227831339 : Int) * (812750145785349179080106740140797041987034037901933096080496046334782908440261434842736239386730496986005449710748299475543 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (44073677826395576980378135474472243105902983232198161356315221568098936688078376645718038778726750185204751370249305119440807959442077 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanH0) = N3.frac (44073677826395576980378135474472243105902983232198161356315221568098936688078376645718038778726750185204751370249305119440807959442077) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54227831339 : Int) * (646646363351404464682657585071093987022905183697006214719406450456048321521949437932061086075717116073633676646537892909038453521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35066229927797672099582737681524329052495157031310065491038792205519248011926317906665657516359149153916492922058919974943781326202178694619 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanP6) = N3.frac (35066229927797672099582737681524329052495157031310065491038792205519248011926317906665657516359149153916492922058919974943781326202178694619) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35066229927797672099582737681524329052495157031310065491038792205519248011926317906665657516359149153916492922058919974943781326202178694619 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35066229927797672099582737681524329052495157031310065491038792205519248011926317906665657516359149153916492922058919974943781326202178694619 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanP6) / (13 : Rat)) = N3.frac (35066229927797672099582737681524329052495157031310065491038792205519248011926317906665657516359149153916492922058919974943781326202178694619) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((44073677826395576980378135474472243105902983232198161356315221568098936688078376645718038778726750185204751370249305119440807959442077 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35066229927797672099582737681524329052495157031310065491038792205519248011926317906665657516359149153916492922058919974943781326202178694619 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanH0) - ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanP6) / (13 : Rat))) = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((44073677826395576980378135474472243105902983232198161356315221568098936688078376645718038778726750185204751370249305119440807959442077 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35066229927797672099582737681524329052495157031310065491038792205519248011926317906665657516359149153916492922058919974943781326202178694619 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (692663492166182963365762054975135100125379930099113559703729721270126427119659029500854770109755150512083691060099661644471639128182434061409573509664048983161 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanH0) + ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanP6) / (13 : Rat))) = N3.frac (692663492166182963365762054975135100125379930099113559703729721270126427119659029500854770109755150512083691060099661644471639128182434061409573509664048983161) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13556957835 : Int) * 1099511627776 - (54227831339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082E0AtanUp - q11EdgeS001G027082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((692663492166182963365762054975135100125379930099113559703729721270126427119659029500854770109755150512083691060099661644471639128182434061409573509664048983161 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanH0) + ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G027082E0AtanUp - q11EdgeS001G027082E0AtanDown)) = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082E0AtanSeries.lo = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_700680574e3a3345
  have hBridge52 : q11EdgeS001G027082E0AtanSeries.hi = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf7e37a9920a7c66
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanH0) - ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanP6) / (13 : Rat))) = q11EdgeS001G027082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanH0) + ((q11EdgeS001G027082E0AtanDown * q11EdgeS001G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G027082E0AtanUp - q11EdgeS001G027082E0AtanDown)) = q11EdgeS001G027082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4b2345b81468a724 : q11EdgeS001G027082E0AtanShifted.lo = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a2d0660ca8ab472 : q11EdgeS001G027082E0AtanShifted.hi = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanShifted_exact : atanS q11EdgeS001G027082E0AtanReduced = q11EdgeS001G027082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082E0AtanReduced q11EdgeS001G027082E0AtanRatio q11EdgeS001G027082E0AtanIndex q11EdgeS001G027082E0AtanSeries q11EdgeS001G027082E0AtanShifted
    q11EdgeS001G027082E0AtanIndex_exact q11EdgeS001G027082E0AtanRatio_exact q11EdgeS001G027082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E0AtanSeries.lo = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_700680574e3a3345
  have hBridge5 : q11EdgeS001G027082E0AtanSeries.hi = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf7e37a9920a7c66
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082E0AtanSeries.lo) = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082E0AtanSeries.hi) = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082E0AtanShifted.lo = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b2345b81468a724
  have hBridge17 : q11EdgeS001G027082E0AtanShifted.hi = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a2d0660ca8ab472
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082E0AtanSeries.lo) = q11EdgeS001G027082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082E0AtanSeries.hi) = q11EdgeS001G027082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3393eff84b5f647a : q11EdgeS001G027082E0AtanPositive.lo = N3.frac (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62de2d8d19dfadc3 : q11EdgeS001G027082E0AtanPositive.hi = N3.frac (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082E0AtanPositive_exact : atanP q11EdgeS001G027082E0AtanMagnitude = q11EdgeS001G027082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082E0AtanMagnitude q11EdgeS001G027082E0AtanReduced q11EdgeS001G027082E0AtanShifted q11EdgeS001G027082E0AtanPositive
    q11EdgeS001G027082E0AtanReduced_exact q11EdgeS001G027082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E0AtanMagnitude = N3.frac (751873967119392406729) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (751873967119392406729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714791599231892406728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082E0AtanShifted.lo = N3.frac (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b2345b81468a724
  have hBridge24 : q11EdgeS001G027082E0AtanShifted.hi = N3.frac (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a2d0660ca8ab472
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (692663492178966523679306043162642740781382946121154069097942778132894674869324926771321710324147804004128690681999152927413799248939293521816259037993307253881 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082E0AtanShifted.hi) = N3.frac (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (692663492166182941274037200462601677388255190738786256631780791544785167765219940023728522596174869312719455753835694677081098231062849846827338002291471373191 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082E0AtanShifted.lo) = N3.frac (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082E0AtanPositive.lo = N3.frac (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3393eff84b5f647a
  have hBridge46 : q11EdgeS001G027082E0AtanPositive.hi = N3.frac (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62de2d8d19dfadc3
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082E0AtanShifted.hi) = q11EdgeS001G027082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082E0AtanShifted.lo) = q11EdgeS001G027082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082E0AtanValue_exact : atanI q11EdgeS001G027082E0AtanArgument = q11EdgeS001G027082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082E0AtanArgument q11EdgeS001G027082E0AtanMagnitude q11EdgeS001G027082E0AtanPositive q11EdgeS001G027082E0AtanValue
    q11EdgeS001G027082E0AtanMagnitude_exact q11EdgeS001G027082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E0AtanArgument = N3.frac (751873967119392406729) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (751873967119392406729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751873967119392406729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082E0AtanPositive.lo = N3.frac (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3393eff84b5f647a
  have hBridge10 : q11EdgeS001G027082E0AtanPositive.hi = N3.frac (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62de2d8d19dfadc3
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1672924899699 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8923953793903439065008904172553867845495501237370839980583073067509467615208660390586366318613408293349128548395364570991373199438420882843921429475421643646613522703450112 rfl
  have hInt13 : (407904364687578562871691944893120523583043110614572253597536991900129874189725707672071763972521599770770542487184797427509400292415112908096337055977136537221210535102406187 : Int) * 1099511627776 < ((1672924899699 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 259166736992790580089071331997626502721047482333556166278098489979563890310334185654353454242878142177308490881651805244663520111669592808223684980094472756353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G027082E0AtanPositive.lo) = N3.frac (1672924899699) 1099511627776 := root129_rdn_cert (1672924899699 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1672924899701 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8924418564797219064044964781352496953314401122522034649879689448123446954189294074564931413222185071004681886679531129294121189597092430198012806632665616898041201645584383 rfl
  have hInt17 : (407904364687822390357263752921258268111818420459790217303133111408364405520459594513101983738528192302451869148283947117315628396162418376830009338917980787360851850841661909 : Int) * 1099511627776 ≤ (1672924899701 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259166272221896800090035271388827873613228582448404971608801873598949910971353551970374889148269365399652937543367638686360772121510921260869593602937228783101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G027082E0AtanPositive.hi) = N3.frac (1672924899701) 1099511627776 := root129_rup_cert (1672924899701 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082E0AtanValue.lo = N3.frac (1672924899699) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082E0AtanValue.hi = N3.frac (1672924899701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672924899699 : Int) * 1099511627776 = (1672924899699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082E0AtanPositive.lo) = q11EdgeS001G027082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672924899701 : Int) * 1099511627776 = (1672924899701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082E0AtanPositive.hi) = q11EdgeS001G027082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082E0 : EV := ⟨⟨((-7991103619 : Rat) / 68719476736), ((-127857657617 : Rat) / 1099511627776)⟩, ⟨((1927438323633 : Rat) / 2199023255552), ((1927438323871 : Rat) / 2199023255552)⟩, ⟨((1672924899699 : Rat) / 1099511627776), ((1672924899701 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082E0AtU_exact : edge q11EdgeS001G027082E0U q11EdgeS001G027082Y = q11EdgeS001G027082E0 := by
  refine q11Edge082_exact q11EdgeS001G027082E0U q11EdgeS001G027082Y q11EdgeS001G027082E0LogArgument q11EdgeS001G027082E0AtanArgument q11EdgeS001G027082E0LogValue q11EdgeS001G027082E0AtanValue q11EdgeS001G027082E0
    q11EdgeS001G027082E0LogArgument_exact q11EdgeS001G027082E0AtanArgument_exact q11EdgeS001G027082E0LogValue_exact q11EdgeS001G027082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082E0U = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge5 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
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
  have hInt17 : 0 < (313339100403512605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313339100403512604999 rfl
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (751873967119392406729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751873967119392406729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082E0LogValue.lo = N3.frac (1927438323633) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082E0LogValue.hi = N3.frac (1927438323871) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1927438323633 : Int) * (2199023255552 : Int) = (1927438323633 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.lo) = N3.frac (1927438323633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1927438323871 : Int) * (2199023255552 : Int) = (1927438323871 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.hi) = N3.frac (1927438323871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082E0AtanValue.lo = N3.frac (1672924899699) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082E0AtanValue.hi = N3.frac (1672924899701) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1927438323633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271584931919 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.lo) - (1 : Rat)) = N3.frac (-271584931919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751873967119392406729 : Int) * (-271584931919 : Int) * (689039968661067285503368232960000 : Int) = (-204197640171788631326141022482951 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.lo) - (1 : Rat))) = N3.frac (-204197640171788631326141022482951) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1672924899699 : Int) * (2153249902065835267198025728 : Int) = (387725103617483475099140625 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.lo) = N3.frac (387725103617483475099140625) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-204197640171788631326141022482951 : Int) * 2153249902065835267198025728 + (387725103617483475099140625 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (-80125607014193919294416022482951 : Int) * 689039968661067285503368232960000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.lo)) = N3.frac (-80125607014193919294416022482951) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1927438323871 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271584931681 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.hi) - (1 : Rat)) = N3.frac (-271584931681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751873967119392406729 : Int) * (-271584931681 : Int) * (689039968661067285503368232960000 : Int) = (-204197639992842627151725629681449 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.hi) - (1 : Rat))) = N3.frac (-204197639992842627151725629681449) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1672924899701 : Int) * (2153249902065835267198025728 : Int) = (387725103617947004697734375 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.hi) = N3.frac (387725103617947004697734375) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-204197639992842627151725629681449 : Int) * 2153249902065835267198025728 + (387725103617947004697734375 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (-80125606835099585648450629681449 : Int) * 689039968661067285503368232960000 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.hi)) = N3.frac (-80125606835099585648450629681449) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-127857657904 : Int) * 689039968661067285503368232960000 ≤ (-80125607014193919294416022482951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 533182573491019701975790097793024 rfl
  have hInt80 : (-80125607014193919294416022482951 : Int) * 1099511627776 < ((-127857657904 : Int)+1) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155857395170047583527578135166975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.lo))) = N3.frac (-127857657904) 1099511627776 := root129_rdn_cert (-127857657904 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-127857657617 : Int)-1) * 689039968661067285503368232960000 < (-80125606835099585648450629681449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384053848959229982155172348952575 rfl
  have hInt84 : (-80125606835099585648450629681449 : Int) * 1099511627776 ≤ (-127857657617 : Int) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304986119701837303348195884007424 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.hi))) = N3.frac (-127857657617) 1099511627776 := root129_rup_cert (-127857657617 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082E0.g.lo = N3.frac (-7991103619) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-127857657904 : Int) * 68719476736 = (-7991103619 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.lo))) = q11EdgeS001G027082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082E0.g.hi = N3.frac (-127857657617) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-127857657617 : Int) * 1099511627776 = (-127857657617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082E0AtanValue.hi))) = q11EdgeS001G027082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082E0.l.lo = N3.frac (1927438323633) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1927438323633 : Int) * 2199023255552 = (1927438323633 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.lo) = q11EdgeS001G027082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082E0.l.hi = N3.frac (1927438323871) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1927438323871 : Int) * 2199023255552 = (1927438323871 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082E0LogValue.hi) = q11EdgeS001G027082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082E0.a.lo = N3.frac (1672924899699) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672924899699 : Int) * 1099511627776 = (1672924899699 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082E0AtanValue.lo = q11EdgeS001G027082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082E0.a.hi = N3.frac (1672924899701) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672924899701 : Int) * 1099511627776 = (1672924899701 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082E0AtanValue.hi = q11EdgeS001G027082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082E0_exact : edge (q11EdgeS001G027082X) q11EdgeS001G027082Y = q11EdgeS001G027082E0 := by
  rw [q11EdgeS001G027082E0U_exact]
  exact q11EdgeS001G027082E0AtU_exact

end Li2Lean.P0.Q11Data
end
