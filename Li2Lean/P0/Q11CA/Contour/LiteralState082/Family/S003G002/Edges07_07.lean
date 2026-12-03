/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082P07U : Rat := ((793797635931617189723 : Rat) / 630550003190388025625)
def q11EdgeS003G002082P07LogArgument : Rat := ((648305169142320422960377060897380176816729 : Rat) / 397593306523398349294263254051385656640625)
def q11EdgeS003G002082P07AtanArgument : Rat := ((793797635931617189723 : Rat) / 134872096193750000000)
theorem q11EdgeS003G002082P07U_exact : q11EdgeS003G002082X - pinnedEdge 7 = q11EdgeS003G002082P07U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (36 : Int) * 5044400025523104205000) * (630550003190388025625 : Int) = (793797635931617189723 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 7) = N3.frac (793797635931617189723) (630550003190388025625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P07U = N3.frac (793797635931617189723) (630550003190388025625) := rfl
  have hInt9 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (793797635931617189723 : Int) * 630550003190388025625 = (793797635931617189723 : Int) * 630550003190388025625 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 7) = q11EdgeS003G002082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P07LogArgument_exact : q11EdgeS003G002082P07U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P07LogArgument := by
  have hBridge1 : q11EdgeS003G002082P07U = N3.frac (793797635931617189723) (630550003190388025625) := rfl
  have hInt2 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (793797635931617189723 : Int) * (793797635931617189723 : Int) * (397593306523398349294263254051385656640625 : Int) = (630114686810624269722837998397380176816729 : Int) * 630550003190388025625 * 630550003190388025625 := rfl
  have hBridge6 : (q11EdgeS003G002082P07U * q11EdgeS003G002082P07U) = N3.frac (630114686810624269722837998397380176816729) (397593306523398349294263254051385656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07U ^ 2) = (q11EdgeS003G002082P07U * q11EdgeS003G002082P07U) := pow_two q11EdgeS003G002082P07U
  have hBridge8 : (q11EdgeS003G002082P07U ^ 2) = N3.frac (630114686810624269722837998397380176816729) (397593306523398349294263254051385656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((630114686810624269722837998397380176816729 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 397593306523398349294263254051385656640625) * (397593306523398349294263254051385656640625 : Int) = (648305169142320422960377060897380176816729 : Int) * 397593306523398349294263254051385656640625 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P07U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (648305169142320422960377060897380176816729) (397593306523398349294263254051385656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P07LogArgument = N3.frac (648305169142320422960377060897380176816729) (397593306523398349294263254051385656640625) := rfl
  have hInt23 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648305169142320422960377060897380176816729 : Int) * 397593306523398349294263254051385656640625 = (648305169142320422960377060897380176816729 : Int) * 397593306523398349294263254051385656640625 := rfl
  have hBridge26 : ((q11EdgeS003G002082P07U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P07AtanArgument_exact : q11EdgeS003G002082P07U / q11EdgeS003G002082Y = q11EdgeS003G002082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P07U = N3.frac (793797635931617189723) (630550003190388025625) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134872096193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (793797635931617189723 : Int) * 1008880005104620841 * (134872096193750000000 : Int) = (793797635931617189723 : Int) * 630550003190388025625 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P07U / q11EdgeS003G002082Y) = N3.frac (793797635931617189723) (134872096193750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P07AtanArgument = N3.frac (793797635931617189723) (134872096193750000000) := rfl
  have hInt10 : (134872096193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (134872096193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793797635931617189723 : Int) * 134872096193750000000 = (793797635931617189723 : Int) * 134872096193750000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P07U / q11EdgeS003G002082Y) = q11EdgeS003G002082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P07LogK : Int := 1
def q11EdgeS003G002082P07LogDown : Rat := ((448208672105 : Rat) / 549755813888)
def q11EdgeS003G002082P07LogUp : Rat := ((896417344211 : Rat) / 1099511627776)
def q11EdgeS003G002082P07LogY : Rat := ((-101547141783 : Rat) / 997964485993)
theorem q11EdgeS003G002082P07LogK_exact : logRed q11EdgeS003G002082P07LogArgument = q11EdgeS003G002082P07LogK := by
  have hBridge1 : q11EdgeS003G002082P07LogArgument = N3.frac (648305169142320422960377060897380176816729) (397593306523398349294263254051385656640625) := rfl
  have hInt2 : (397593306523398349294263254051385656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (141846678322943195080973112111175365003994 : Int) * 648305169142320422960377060897380176816729 + (-231291456052266729096271620213460861429465 : Int) * 397593306523398349294263254051385656640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P07LogArgument.num = (648305169142320422960377060897380176816729 : Int) ∧ q11EdgeS003G002082P07LogArgument.den = (397593306523398349294263254051385656640625 : Nat) := N3.canonical hInt2 (141846678322943195080973112111175365003994) (-231291456052266729096271620213460861429465) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 648305169142320422960377060897380176816729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (648305169142320422960377060897380176816729 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 648305169142320422960377060897380176816729 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397593306523398349294263254051385656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397593306523398349294263254051385656640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397593306523398349294263254051385656640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648305169142320422960377060897380176816729 : Int) * 1 * (397593306523398349294263254051385656640625 : Int) = (648305169142320422960377060897380176816729 : Int) * 397593306523398349294263254051385656640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P07LogArgument / pow2z (0 : Int)) = N3.frac (648305169142320422960377060897380176816729) (397593306523398349294263254051385656640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (397593306523398349294263254051385656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397593306523398349294263254051385656640624 rfl
  have hInt41 : (4 : Int) * 397593306523398349294263254051385656640625 < (648305169142320422960377060897380176816729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354542281333367871704078166486597903887686 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G002082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 648305169142320422960377060897380176816729 : Int) - (Nat.log2 397593306523398349294263254051385656640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G002082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G002082P07LogDown_exact : rdn (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK) = q11EdgeS003G002082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogArgument = N3.frac (648305169142320422960377060897380176816729) (397593306523398349294263254051385656640625) := rfl
  have hInt10 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795186613046796698588526508102771313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648305169142320422960377060897380176816729 : Int) * 1 * (795186613046796698588526508102771313281250 : Int) = (648305169142320422960377060897380176816729 : Int) * 397593306523398349294263254051385656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK) = N3.frac (648305169142320422960377060897380176816729) (795186613046796698588526508102771313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795186613046796698588526508102771313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896417344210 : Int) * 795186613046796698588526508102771313281250 ≤ (648305169142320422960377060897380176816729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513301062410199007337851113124375028802204 rfl
  have hInt18 : (648305169142320422960377060897380176816729 : Int) * 1099511627776 < ((896417344210 : Int)+1) * 795186613046796698588526508102771313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281885550636597691250675394978396284479045 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK)) = N3.frac (896417344210) 1099511627776 := root129_rdn_cert (896417344210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P07LogDown = N3.frac (448208672105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896417344210 : Int) * 549755813888 = (448208672105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK)) = q11EdgeS003G002082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P07LogUp_exact : rup (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK) = q11EdgeS003G002082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogArgument = N3.frac (648305169142320422960377060897380176816729) (397593306523398349294263254051385656640625) := rfl
  have hInt10 : (397593306523398349294263254051385656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795186613046796698588526508102771313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648305169142320422960377060897380176816729 : Int) * 1 * (795186613046796698588526508102771313281250 : Int) = (648305169142320422960377060897380176816729 : Int) * 397593306523398349294263254051385656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK) = N3.frac (648305169142320422960377060897380176816729) (795186613046796698588526508102771313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795186613046796698588526508102771313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896417344211 : Int)-1) * 795186613046796698588526508102771313281250 < (648305169142320422960377060897380176816729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513301062410199007337851113124375028802203 rfl
  have hInt18 : (648305169142320422960377060897380176816729 : Int) * 1099511627776 ≤ (896417344211 : Int) * 795186613046796698588526508102771313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281885550636597691250675394978396284479046 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK)) = N3.frac (896417344211) 1099511627776 := root129_rup_cert (896417344211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P07LogUp = N3.frac (896417344211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896417344211 : Int) * 1099511627776 = (896417344211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P07LogArgument / pow2z q11EdgeS003G002082P07LogK)) = q11EdgeS003G002082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P07LogY_exact : logCoordinate q11EdgeS003G002082P07LogDown = q11EdgeS003G002082P07LogY := by
  have hBridge1 : q11EdgeS003G002082P07LogDown = N3.frac (448208672105) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((448208672105 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-101547141783 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P07LogDown - (1 : Rat)) = N3.frac (-101547141783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((448208672105 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (997964485993 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P07LogDown + (1 : Rat)) = N3.frac (997964485993) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101547141783 : Int) * 549755813888 * (997964485993 : Int) = (-101547141783 : Int) * 549755813888 * (997964485993 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P07LogDown - (1 : Rat)) / (q11EdgeS003G002082P07LogDown + (1 : Rat))) = N3.frac (-101547141783) (997964485993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P07LogDown = ((q11EdgeS003G002082P07LogDown - (1 : Rat)) / (q11EdgeS003G002082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P07LogDown = N3.frac (-101547141783) (997964485993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt23 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101547141783 : Int) * 997964485993 = (-101547141783 : Int) * 997964485993 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P07LogDown = q11EdgeS003G002082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P07LogH0 : Rat := ((378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148 : Rat) / 377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865)
def q11EdgeS003G002082P07LogH1 : Rat := ((381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841 : Rat) / 1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155)
def q11EdgeS003G002082P07LogH2 : Rat := ((76631480210040984124259151646155381568660414411292179551661696307221263968 : Rat) / 380321825460030337035047494167670500018925487200156306814082677333518674865)
def q11EdgeS003G002082P07LogH3 : Rat := ((10999319379225370576241680330367906923364340378391 : Rat) / 76374973302141503308575802620201424637212889200877)
def q11EdgeS003G002082P07LogH4 : Rat := ((11048070666374669964928340 : Rat) / 98597378415023996626408851)
def q11EdgeS003G002082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P07LogP1 : Rat := ((10311822004296704419089 : Rat) / 995933115303272693196049)
def q11EdgeS003G002082P07LogP2 : Rat := ((106333673048297702330980009181018940947589921 : Rat) / 991882770157681861150335098963654865418349210401)
def q11EdgeS003G002082P07LogP3 : Rat := ((1096493909537127672330636575167399999236260469655382346704896401969 : Rat) / 987848897298780096194928556279663636412793473247159238478136824242905649)
def q11EdgeS003G002082P07LogP4 : Rat := ((11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241 : Rat) / 983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801)
def q11EdgeS003G002082P07LogP5 : Rat := ((116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449 : Rat) / 979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249)
def q11EdgeS003G002082P07LogP6 : Rat := ((1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961 : Rat) / 975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201)
theorem q11EdgeS003G002082P07LogH6_exact : hsum (q11EdgeS003G002082P07LogY ^ 2) 6 0 = q11EdgeS003G002082P07LogH6 := by
  have hBridge1 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt2 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge6 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge8 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P07LogH5_exact : hsum (q11EdgeS003G002082P07LogY ^ 2) 5 1 = q11EdgeS003G002082P07LogH5 := by
  have hBridge1 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt2 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge6 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge8 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10311822004296704419089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 995933115303272693196049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH6)) = q11EdgeS003G002082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 5 0 q11EdgeS003G002082P07LogH6 q11EdgeS003G002082P07LogH5 q11EdgeS003G002082P07LogH6_exact hBridge32
theorem q11EdgeS003G002082P07LogH4_exact : hsum (q11EdgeS003G002082P07LogY ^ 2) 4 2 = q11EdgeS003G002082P07LogH4 := by
  have hBridge1 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt2 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge6 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge8 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogH4 = N3.frac (11048070666374669964928340) (98597378415023996626408851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10955264268335999625156539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10311822004296704419089 : Int) * (1 : Int) * (10955264268335999625156539 : Int) = (10311822004296704419089 : Int) * 995933115303272693196049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH5) = N3.frac (10311822004296704419089) (10955264268335999625156539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10955264268335999625156539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98597378415023996626408851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10955264268335999625156539 + (10311822004296704419089 : Int) * 9) * (98597378415023996626408851 : Int) = (11048070666374669964928340 : Int) * 9 * 10955264268335999625156539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH5)) = N3.frac (11048070666374669964928340) (98597378415023996626408851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98597378415023996626408851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98597378415023996626408851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11048070666374669964928340 : Int) * 98597378415023996626408851 = (11048070666374669964928340 : Int) * 98597378415023996626408851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH5)) = q11EdgeS003G002082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 4 1 q11EdgeS003G002082P07LogH5 q11EdgeS003G002082P07LogH4 q11EdgeS003G002082P07LogH5_exact hBridge32
theorem q11EdgeS003G002082P07LogH3_exact : hsum (q11EdgeS003G002082P07LogY ^ 2) 3 3 = q11EdgeS003G002082P07LogH3 := by
  have hBridge1 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt2 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge6 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge8 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogH3 = N3.frac (10999319379225370576241680330367906923364340378391) (76374973302141503308575802620201424637212889200877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P07LogH4 = N3.frac (11048070666374669964928340) (98597378415023996626408851) := rfl
  have hInt19 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98597378415023996626408851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10910710471734500472653686088600203519601841314411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10311822004296704419089 : Int) * (11048070666374669964928340 : Int) * (10910710471734500472653686088600203519601841314411 : Int) = (12658415355838586226856320252529057680357009140 : Int) * 995933115303272693196049 * 98597378415023996626408851 := rfl
  have hBridge23 : ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH4) = N3.frac (12658415355838586226856320252529057680357009140) (10910710471734500472653686088600203519601841314411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10910710471734500472653686088600203519601841314411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76374973302141503308575802620201424637212889200877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10910710471734500472653686088600203519601841314411 + (12658415355838586226856320252529057680357009140 : Int) * 7) * (76374973302141503308575802620201424637212889200877 : Int) = (10999319379225370576241680330367906923364340378391 : Int) * 7 * 10910710471734500472653686088600203519601841314411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH4)) = N3.frac (10999319379225370576241680330367906923364340378391) (76374973302141503308575802620201424637212889200877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76374973302141503308575802620201424637212889200877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76374973302141503308575802620201424637212889200877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10999319379225370576241680330367906923364340378391 : Int) * 76374973302141503308575802620201424637212889200877 = (10999319379225370576241680330367906923364340378391 : Int) * 76374973302141503308575802620201424637212889200877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH4)) = q11EdgeS003G002082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 3 2 q11EdgeS003G002082P07LogH4 q11EdgeS003G002082P07LogH3 q11EdgeS003G002082P07LogH4_exact hBridge32
theorem q11EdgeS003G002082P07LogH2_exact : hsum (q11EdgeS003G002082P07LogY ^ 2) 2 4 = q11EdgeS003G002082P07LogH2 := by
  have hBridge1 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt2 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge6 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge8 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogH2 = N3.frac (76631480210040984124259151646155381568660414411292179551661696307221263968) (380321825460030337035047494167670500018925487200156306814082677333518674865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P07LogH3 = N3.frac (10999319379225370576241680330367906923364340378391) (76374973302141503308575802620201424637212889200877) := rfl
  have hInt19 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76374973302141503308575802620201424637212889200877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76064365092006067407009498833534100003785097440031261362816535466703734973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10311822004296704419089 : Int) * (10999319379225370576241680330367906923364340378391 : Int) * (76064365092006067407009498833534100003785097440031261362816535466703734973 : Int) = (113423023606983343449930562524256312975063394252183637769032168103505799 : Int) * 995933115303272693196049 * 76374973302141503308575802620201424637212889200877 := rfl
  have hBridge23 : ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH3) = N3.frac (113423023606983343449930562524256312975063394252183637769032168103505799) (76064365092006067407009498833534100003785097440031261362816535466703734973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76064365092006067407009498833534100003785097440031261362816535466703734973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380321825460030337035047494167670500018925487200156306814082677333518674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76064365092006067407009498833534100003785097440031261362816535466703734973 + (113423023606983343449930562524256312975063394252183637769032168103505799 : Int) * 5) * (380321825460030337035047494167670500018925487200156306814082677333518674865 : Int) = (76631480210040984124259151646155381568660414411292179551661696307221263968 : Int) * 5 * 76064365092006067407009498833534100003785097440031261362816535466703734973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH3)) = N3.frac (76631480210040984124259151646155381568660414411292179551661696307221263968) (380321825460030337035047494167670500018925487200156306814082677333518674865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380321825460030337035047494167670500018925487200156306814082677333518674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380321825460030337035047494167670500018925487200156306814082677333518674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76631480210040984124259151646155381568660414411292179551661696307221263968 : Int) * 380321825460030337035047494167670500018925487200156306814082677333518674865 = (76631480210040984124259151646155381568660414411292179551661696307221263968 : Int) * 380321825460030337035047494167670500018925487200156306814082677333518674865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH3)) = q11EdgeS003G002082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 2 3 q11EdgeS003G002082P07LogH3 q11EdgeS003G002082P07LogH2 q11EdgeS003G002082P07LogH3_exact hBridge32
theorem q11EdgeS003G002082P07LogH1_exact : hsum (q11EdgeS003G002082P07LogY ^ 2) 1 5 = q11EdgeS003G002082P07LogH1 := by
  have hBridge1 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt2 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge6 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge8 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogH1 = N3.frac (381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841) (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P07LogH2 = N3.frac (76631480210040984124259151646155381568660414411292179551661696307221263968) (380321825460030337035047494167670500018925487200156306814082677333518674865) := rfl
  have hInt19 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380321825460030337035047494167670500018925487200156306814082677333518674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (378775100448235545846315792773282389861971271681618016459983842732855695443152016975658964133608385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10311822004296704419089 : Int) * (76631480210040984124259151646155381568660414411292179551661696307221263968 : Int) * (378775100448235545846315792773282389861971271681618016459983842732855695443152016975658964133608385 : Int) = (790210183851728060654000600042668068644392988698681928999756384800494241949401173473413767085152 : Int) * 995933115303272693196049 * 380321825460030337035047494167670500018925487200156306814082677333518674865 := rfl
  have hBridge23 : ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH2) = N3.frac (790210183851728060654000600042668068644392988698681928999756384800494241949401173473413767085152) (378775100448235545846315792773282389861971271681618016459983842732855695443152016975658964133608385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (378775100448235545846315792773282389861971271681618016459983842732855695443152016975658964133608385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 378775100448235545846315792773282389861971271681618016459983842732855695443152016975658964133608385 + (790210183851728060654000600042668068644392988698681928999756384800494241949401173473413767085152 : Int) * 3) * (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 : Int) = (381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841 : Int) * 3 * 378775100448235545846315792773282389861971271681618016459983842732855695443152016975658964133608385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH2)) = N3.frac (381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841) (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841 : Int) * 1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 = (381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841 : Int) * 1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH2)) = q11EdgeS003G002082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 1 4 q11EdgeS003G002082P07LogH2 q11EdgeS003G002082P07LogH1 q11EdgeS003G002082P07LogH2_exact hBridge32
theorem q11EdgeS003G002082P07LogH0_exact : hsum (q11EdgeS003G002082P07LogY ^ 2) 0 6 = q11EdgeS003G002082P07LogH0 := by
  have hBridge1 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt2 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge6 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge8 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P07LogH0 = N3.frac (378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148) (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P07LogH1 = N3.frac (381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841) (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155) := rfl
  have hInt19 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10311822004296704419089 : Int) * (381145730999790730028277794573410394067904450647714062246983111887257178169000220496079205434863841 : Int) * (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) = (1310102311922464864001787890680097495484583330632047360342551268800060015768449011967499976473422478806147110523905420283 : Int) * 995933115303272693196049 * 1136325301344706637538947378319847169585913815044854049379951528198567086329456050926976892400825155 := rfl
  have hBridge23 : ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH1) = N3.frac (1310102311922464864001787890680097495484583330632047360342551268800060015768449011967499976473422478806147110523905420283) (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 + (1310102311922464864001787890680097495484583330632047360342551268800060015768449011967499976473422478806147110523905420283 : Int) * 1) * (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) = (378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148 : Int) * 1 * 377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH1)) = N3.frac (378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148) (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148 : Int) * 377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 = (378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148 : Int) * 377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P07LogY ^ 2) * q11EdgeS003G002082P07LogH1)) = q11EdgeS003G002082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 0 5 q11EdgeS003G002082P07LogH1 q11EdgeS003G002082P07LogH0 q11EdgeS003G002082P07LogH1_exact hBridge32
theorem q11EdgeS003G002082P07LogP0_exact : (q11EdgeS003G002082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P07LogP0 := by
  have hBridge1 : q11EdgeS003G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P07LogP1_exact : (q11EdgeS003G002082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P07LogP1 := by
  have hBridge1 : q11EdgeS003G002082P07LogP1 = N3.frac (10311822004296704419089) (995933115303272693196049) := rfl
  have hBridge2 : q11EdgeS003G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt4 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge8 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge10 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10311822004296704419089 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 1 * 995933115303272693196049 := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogP0 * (q11EdgeS003G002082P07LogY ^ 2)) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10311822004296704419089 : Int) * 995933115303272693196049 = (10311822004296704419089 : Int) * 995933115303272693196049 := rfl
  have hBridge19 : (q11EdgeS003G002082P07LogP0 * (q11EdgeS003G002082P07LogY ^ 2)) = q11EdgeS003G002082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 0 q11EdgeS003G002082P07LogP0 q11EdgeS003G002082P07LogP1 q11EdgeS003G002082P07LogP0_exact hBridge19
theorem q11EdgeS003G002082P07LogP2_exact : (q11EdgeS003G002082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P07LogP2 := by
  have hBridge1 : q11EdgeS003G002082P07LogP2 = N3.frac (106333673048297702330980009181018940947589921) (991882770157681861150335098963654865418349210401) := rfl
  have hBridge2 : q11EdgeS003G002082P07LogP1 = N3.frac (10311822004296704419089) (995933115303272693196049) := rfl
  have hBridge3 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt4 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge8 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge10 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge9.trans hBridge8
  have hInt11 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (991882770157681861150335098963654865418349210401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10311822004296704419089 : Int) * (10311822004296704419089 : Int) * (991882770157681861150335098963654865418349210401 : Int) = (106333673048297702330980009181018940947589921 : Int) * 995933115303272693196049 * 995933115303272693196049 := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogP1 * (q11EdgeS003G002082P07LogY ^ 2)) = N3.frac (106333673048297702330980009181018940947589921) (991882770157681861150335098963654865418349210401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (991882770157681861150335098963654865418349210401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991882770157681861150335098963654865418349210401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106333673048297702330980009181018940947589921 : Int) * 991882770157681861150335098963654865418349210401 = (106333673048297702330980009181018940947589921 : Int) * 991882770157681861150335098963654865418349210401 := rfl
  have hBridge19 : (q11EdgeS003G002082P07LogP1 * (q11EdgeS003G002082P07LogY ^ 2)) = q11EdgeS003G002082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 1 q11EdgeS003G002082P07LogP1 q11EdgeS003G002082P07LogP2 q11EdgeS003G002082P07LogP1_exact hBridge19
theorem q11EdgeS003G002082P07LogP3_exact : (q11EdgeS003G002082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P07LogP3 := by
  have hBridge1 : q11EdgeS003G002082P07LogP3 = N3.frac (1096493909537127672330636575167399999236260469655382346704896401969) (987848897298780096194928556279663636412793473247159238478136824242905649) := rfl
  have hBridge2 : q11EdgeS003G002082P07LogP2 = N3.frac (106333673048297702330980009181018940947589921) (991882770157681861150335098963654865418349210401) := rfl
  have hBridge3 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt4 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge8 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge10 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge9.trans hBridge8
  have hInt11 : (991882770157681861150335098963654865418349210401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (987848897298780096194928556279663636412793473247159238478136824242905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106333673048297702330980009181018940947589921 : Int) * (10311822004296704419089 : Int) * (987848897298780096194928556279663636412793473247159238478136824242905649 : Int) = (1096493909537127672330636575167399999236260469655382346704896401969 : Int) * 991882770157681861150335098963654865418349210401 * 995933115303272693196049 := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogP2 * (q11EdgeS003G002082P07LogY ^ 2)) = N3.frac (1096493909537127672330636575167399999236260469655382346704896401969) (987848897298780096194928556279663636412793473247159238478136824242905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (987848897298780096194928556279663636412793473247159238478136824242905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (987848897298780096194928556279663636412793473247159238478136824242905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1096493909537127672330636575167399999236260469655382346704896401969 : Int) * 987848897298780096194928556279663636412793473247159238478136824242905649 = (1096493909537127672330636575167399999236260469655382346704896401969 : Int) * 987848897298780096194928556279663636412793473247159238478136824242905649 := rfl
  have hBridge19 : (q11EdgeS003G002082P07LogP2 * (q11EdgeS003G002082P07LogY ^ 2)) = q11EdgeS003G002082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 2 q11EdgeS003G002082P07LogP2 q11EdgeS003G002082P07LogP3 q11EdgeS003G002082P07LogP2_exact hBridge19
theorem q11EdgeS003G002082P07LogP4_exact : (q11EdgeS003G002082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P07LogP4 := by
  have hBridge1 : q11EdgeS003G002082P07LogP4 = N3.frac (11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241) (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801) := rfl
  have hBridge2 : q11EdgeS003G002082P07LogP3 = N3.frac (1096493909537127672330636575167399999236260469655382346704896401969) (987848897298780096194928556279663636412793473247159238478136824242905649) := rfl
  have hBridge3 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt4 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge8 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge10 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge9.trans hBridge8
  have hInt11 : (987848897298780096194928556279663636412793473247159238478136824242905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1096493909537127672330636575167399999236260469655382346704896401969 : Int) * (10311822004296704419089 : Int) * (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 : Int) = (11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241 : Int) * 987848897298780096194928556279663636412793473247159238478136824242905649 * 995933115303272693196049 := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogP3 * (q11EdgeS003G002082P07LogY ^ 2)) = N3.frac (11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241) (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241 : Int) * 983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 = (11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241 : Int) * 983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 := rfl
  have hBridge19 : (q11EdgeS003G002082P07LogP3 * (q11EdgeS003G002082P07LogY ^ 2)) = q11EdgeS003G002082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 3 q11EdgeS003G002082P07LogP3 q11EdgeS003G002082P07LogP4 q11EdgeS003G002082P07LogP3_exact hBridge19
theorem q11EdgeS003G002082P07LogP5_exact : (q11EdgeS003G002082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P07LogP5 := by
  have hBridge1 : q11EdgeS003G002082P07LogP5 = N3.frac (116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449) (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249) := rfl
  have hBridge2 : q11EdgeS003G002082P07LogP4 = N3.frac (11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241) (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801) := rfl
  have hBridge3 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt4 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge8 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge10 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge9.trans hBridge8
  have hInt11 : (983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11306850023942273174960200182034883559366673805371639686098502143565625006134138380786241 : Int) * (10311822004296704419089 : Int) * (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 : Int) = (116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449 : Int) * 983831429735676742457963098112421791849276030341864977818139851254170637514680563573140166580801 * 995933115303272693196049 := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogP4 * (q11EdgeS003G002082P07LogY ^ 2)) = N3.frac (116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449) (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449 : Int) * 979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 = (116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449 : Int) * 979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 := rfl
  have hBridge19 : (q11EdgeS003G002082P07LogP4 * (q11EdgeS003G002082P07LogY ^ 2)) = q11EdgeS003G002082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 4 q11EdgeS003G002082P07LogP4 q11EdgeS003G002082P07LogP5 q11EdgeS003G002082P07LogP4_exact hBridge19
theorem q11EdgeS003G002082P07LogP6_exact : (q11EdgeS003G002082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P07LogP6 := by
  have hBridge1 : q11EdgeS003G002082P07LogP6 = N3.frac (1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961) (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201) := rfl
  have hBridge2 : q11EdgeS003G002082P07LogP5 = N3.frac (116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449) (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249) := rfl
  have hBridge3 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hInt4 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge8 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge10 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge9.trans hBridge8
  have hInt11 : (979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116594224876170651719413771965398831638760919430937333108839132716280453343606303177166732354129684714988954449 : Int) * (10311822004296704419089 : Int) * (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 : Int) = (1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961 : Int) * 979830300749925372096070076689098453091649668381065673960211744502987643738271928328485917298135569718493677885092455249 * 995933115303272693196049 := rfl
  have hBridge15 : (q11EdgeS003G002082P07LogP5 * (q11EdgeS003G002082P07LogY ^ 2)) = N3.frac (1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961) (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961 : Int) * 975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 = (1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961 : Int) * 975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 := rfl
  have hBridge19 : (q11EdgeS003G002082P07LogP5 * (q11EdgeS003G002082P07LogY ^ 2)) = q11EdgeS003G002082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07LogY ^ 2) 5 q11EdgeS003G002082P07LogP5 q11EdgeS003G002082P07LogP6 q11EdgeS003G002082P07LogP5_exact hBridge19
def q11EdgeS003G002082P07LogPositive : QI := ⟨((537586293393 : Rat) / 1099511627776), ((134396573349 : Rat) / 274877906944)⟩
theorem q11EdgeS003G002082P07LogPositive_exact : logPos q11EdgeS003G002082P07LogArgument q11EdgeS003G002082P07LogK = q11EdgeS003G002082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P07LogArgument q11EdgeS003G002082P07LogK q11EdgeS003G002082P07LogDown q11EdgeS003G002082P07LogUp q11EdgeS003G002082P07LogY q11EdgeS003G002082P07LogH0 q11EdgeS003G002082P07LogP6 q11EdgeS003G002082P07LogPositive
    q11EdgeS003G002082P07LogDown_exact q11EdgeS003G002082P07LogUp_exact q11EdgeS003G002082P07LogY_exact q11EdgeS003G002082P07LogH0_exact q11EdgeS003G002082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P07LogDown = N3.frac (448208672105) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082P07LogUp = N3.frac (896417344211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P07LogY = N3.frac (-101547141783) (997964485993) := rfl
  have hBridge7 : q11EdgeS003G002082P07LogH0 = N3.frac (378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148) (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865) := rfl
  have hBridge8 : q11EdgeS003G002082P07LogP6 = N3.frac (1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961) (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (448208672105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448208672104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (997964485993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997964485992 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101547141783 : Int) * 1 < (0 : Int) * 997964485993 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101547141782 rfl
  have hBridge16 : q11EdgeS003G002082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082P07LogY) = N3.frac (101547141783) (997964485993) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101547141783) (997964485993))
  have hInt18 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101547141783 : Int) * (378544768100643733120988767415983001935769705657342331835024072902450302855003141418434578136255616820426213096284500691148 : Int) * (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 : Int) = (-38440139237528924780807459457941236437889569759622318985819024096243249232128293692528175835912141013993940311778173622189367449036884 : Int) * 997964485993 * 377234665788721268256986979525302904440285122326710284474681521633650242839234692406467078159782194341620065985760595270865 := rfl
  have hBridge22 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0) = N3.frac (-38440139237528924780807459457941236437889569759622318985819024096243249232128293692528175835912141013993940311778173622189367449036884) (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38440139237528924780807459457941236437889569759622318985819024096243249232128293692528175835912141013993940311778173622189367449036884 : Int) * (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 : Int) = (-76880278475057849561614918915882472875779139519244637971638048192486498464256587385056351671824282027987880623556347244378734898073768 : Int) * 1 * 376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) = N3.frac (-76880278475057849561614918915882472875779139519244637971638048192486498464256587385056351671824282027987880623556347244378734898073768) (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (973859096824701570071146217406625196645119696235927120175300391360994328388798150746698191230614119710428359560192811791855442676340538187798583280594907593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101547141783 : Int) * (1202298893652014723420287813910677200963086202432788622392316889514838069107429416377523296962593273485633958637683416056842027076961 : Int) * (973859096824701570071146217406625196645119696235927120175300391360994328388798150746698191230614119710428359560192811791855442676340538187798583280594907593 : Int) = (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463 : Int) * 997964485993 * 975845443894415786032697688511587055077529888795531577059415631750657545754641967857542262286091927670491275431905750922562171148040706316111201 := rfl
  have hBridge32 : ((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) = N3.frac (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463) (973859096824701570071146217406625196645119696235927120175300391360994328388798150746698191230614119710428359560192811791855442676340538187798583280594907593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (997964485993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101547141783 : Int) * (-101547141783 : Int) * (995933115303272693196049 : Int) = (10311822004296704419089 : Int) * 997964485993 * 997964485993 := rfl
  have hBridge37 : (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) = N3.frac (10311822004296704419089) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082P07LogY ^ 2) = (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogY) := pow_two q11EdgeS003G002082P07LogY
  have hBridge39 : (q11EdgeS003G002082P07LogY ^ 2) = N3.frac (10311822004296704419089) (995933115303272693196049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 995933115303272693196049 - (10311822004296704419089 : Int) * 1) * (995933115303272693196049 : Int) = (985621293298975988776960 : Int) * 1 * 995933115303272693196049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2)) = N3.frac (985621293298975988776960) (995933115303272693196049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (973859096824701570071146217406625196645119696235927120175300391360994328388798150746698191230614119710428359560192811791855442676340538187798583280594907593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (995933115303272693196049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (963775827667953536559675645797426792472244345069691537534663351926484009800487874091602528380157050830613121669882772933284420879562837639174464025101598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (985621293298975988776960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463 : Int) * 995933115303272693196049 * (963775827667953536559675645797426792472244345069691537534663351926484009800487874091602528380157050830613121669882772933284420879562837639174464025101598720 : Int) = (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463 : Int) * 973859096824701570071146217406625196645119696235927120175300391360994328388798150746698191230614119710428359560192811791855442676340538187798583280594907593 * (985621293298975988776960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))) = N3.frac (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463) (963775827667953536559675645797426792472244345069691537534663351926484009800487874091602528380157050830613121669882772933284420879562837639174464025101598720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (963775827667953536559675645797426792472244345069691537534663351926484009800487874091602528380157050830613121669882772933284420879562837639174464025101598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463 : Int) * (481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 : Int) = (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463 : Int) * 1 * 963775827667953536559675645797426792472244345069691537534663351926484009800487874091602528380157050830613121669882772933284420879562837639174464025101598720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2)))) = N3.frac (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463) (481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G002082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G002082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((896417344211 : Int) * 549755813888 - (448208672105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G002082P07LogUp - q11EdgeS003G002082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896417344210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448208672105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (896417344210 : Int) = (1 : Int) * 1099511627776 * (448208672105 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082P07LogUp - q11EdgeS003G002082P07LogDown) / q11EdgeS003G002082P07LogDown) = N3.frac (1) (896417344210) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76880278475057849561614918915882472875779139519244637971638048192486498464256587385056351671824282027987880623556347244378734898073768 : Int) * 481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 - (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463 : Int) * 376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945) * (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 : Int) = (-7577483949986595252173563803067510309862119058240489705007988521745990008247591510263680828553725387405268204090847363526362809672152346828153925955439511179 : Int) * 376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 * 481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) = N3.frac (-7577483949986595252173563803067510309862119058240489705007988521745990008247591510263680828553725387405268204090847363526362809672152346828153925955439511179) (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7577483949986595252173563803067510309862119058240489705007988521745990008247591510263680828553725387405268204090847363526362809672152346828153925955439511179 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720) * (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 : Int) = (1730155774035300172062215265390176838386959378140144520044993593092839688337525262000106379355948660800351715040584134333398957035588797314797796511326741570734977024085349 : Int) * 37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) + ((q11EdgeS003G002082P07LogK : Rat) * L2.lo)) = N3.frac (1730155774035300172062215265390176838386959378140144520044993593092839688337525262000106379355948660800351715040584134333398957035588797314797796511326741570734977024085349) (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76880278475057849561614918915882472875779139519244637971638048192486498464256587385056351671824282027987880623556347244378734898073768 : Int) * 481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 + (122090016219225177782763497337854657423744098747693425766141851829428807485938087203553300491046072390007766211420395376991916110817283719761463 : Int) * 376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945) * (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 : Int) = (-7577483949967793389675803125688964731272089440997233113800843734178004163065859473910846363124378179129647108942786167529804068784095591747088064262596245877 : Int) * 376466799342582362412831078052862528167379139465140557260402352759500874247396478740913377884803593900968502198374315316642496333493945 * 481887913833976768279837822898713396236122172534845768767331675963242004900243937045801264190078525415306560834941386466642210439781418819587232012550799360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) = N3.frac (-7577483949967793389675803125688964731272089440997233113800843734178004163065859473910846363124378179129647108942786167529804068784095591747088064262596245877) (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896417344210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7421073873043242231509502472640186302036281457036624839016907809833926875463756630505339468527209291395721036858097351586290040772633849821643372993282310144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7577483949967793389675803125688964731272089440997233113800843734178004163065859473910846363124378179129647108942786167529804068784095591747088064262596245877 : Int) * 896417344210 + (1 : Int) * 37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720) * (7421073873043242231509502472640186302036281457036624839016907809833926875463756630505339468527209291395721036858097351586290040772633849821643372993282310144 : Int) = (-1515496789985280085468184955138435357103649412461013229003827490513160418093345915348308272999466190884186721801675058634060030198924096749283692068191452849 : Int) * 37105369365216211157547512363200931510181407285183124195084539049169634377318783152526697342636046456978605184290486757931450203863169249108216864966411550720 * 896417344210 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) + ((q11EdgeS003G002082P07LogUp - q11EdgeS003G002082P07LogDown) / q11EdgeS003G002082P07LogDown)) = N3.frac (-1515496789985280085468184955138435357103649412461013229003827490513160418093345915348308272999466190884186721801675058634060030198924096749283692068191452849) (7421073873043242231509502472640186302036281457036624839016907809833926875463756630505339468527209291395721036858097351586290040772633849821643372993282310144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7421073873043242231509502472640186302036281457036624839016907809833926875463756630505339468527209291395721036858097351586290040772633849821643372993282310144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1515496789985280085468184955138435357103649412461013229003827490513160418093345915348308272999466190884186721801675058634060030198924096749283692068191452849 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7421073873043242231509502472640186302036281457036624839016907809833926875463756630505339468527209291395721036858097351586290040772633849821643372993282310144) * (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 : Int) = (1730155774041040797908100007816147844351373927805464391136743974225477765308192764648584801323809189377856949990183220790941497000438493458870035034652224528871365503791771 : Int) * 7421073873043242231509502472640186302036281457036624839016907809833926875463756630505339468527209291395721036858097351586290040772633849821643372993282310144 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) + ((q11EdgeS003G002082P07LogUp - q11EdgeS003G002082P07LogDown) / q11EdgeS003G002082P07LogDown)) + ((q11EdgeS003G002082P07LogK : Rat) * L2.hi)) = N3.frac (1730155774041040797908100007816147844351373927805464391136743974225477765308192764648584801323809189377856949990183220790941497000438493458870035034652224528871365503791771) (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537586293393 : Int) * 3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 ≤ (1730155774035300172062215265390176838386959378140144520044993593092839688337525262000106379355948660800351715040584134333398957035588797314797796511326741570734977024085349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2409550595828551532300730378910404554366013297759980620126017644473757144136532712041509135537868079112257312947050346095861441171918413158745281160805632450042436543053824 rfl
  have hInt115 : (1730155774035300172062215265390176838386959378140144520044993593092839688337525262000106379355948660800351715040584134333398957035588797314797796511326741570734977024085349 : Int) * 1099511627776 < ((537586293393 : Int)+1) * 3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129093180608846534939747408412682328242534607702582340983576609940766398011941328230888606031273924612661546943933879933672918174773600496747202451866367549957563456946175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) + ((q11EdgeS003G002082P07LogK : Rat) * L2.lo))) = N3.frac (537586293393) 1099511627776 := root129_rdn_cert (537586293393 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537586293396 : Int)-1) * 3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 < (1730155774041040797908100007816147844351373927805464391136743974225477765308192764648584801323809189377856949990183220790941497000438493458870035034652224528871365503791771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644147911215465453481642749577877022522764966643802502122119706741714902132885498990840584792130728257436462700237523554215953026391977961496625897349793189944432363831295 rfl
  have hInt119 : (1730155774041040797908100007816147844351373927805464391136743974225477765308192764648584801323809189377856949990183220790941497000438493458870035034652224528871365503791771 : Int) * 1099511627776 ≤ (537586293396 : Int) * 3538643776437398067240477787323086882608547905462562961109594254414523542148474040272397741569142003724918859890984226029534359346692013655492483612672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1894495865221932613758835037745209860085782938818760458987474547672808640015588541281557156777011275467482397190746702475318406320300035693995857715322206810055567636168704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) + ((q11EdgeS003G002082P07LogUp - q11EdgeS003G002082P07LogDown) / q11EdgeS003G002082P07LogDown)) + ((q11EdgeS003G002082P07LogK : Rat) * L2.hi))) = N3.frac (537586293396) 1099511627776 := root129_rup_cert (537586293396 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082P07LogPositive.lo = N3.frac (537586293393) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G002082P07LogPositive.hi = N3.frac (134396573349) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537586293393 : Int) * 1099511627776 = (537586293393 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) + ((q11EdgeS003G002082P07LogK : Rat) * L2.lo))) = q11EdgeS003G002082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537586293396 : Int) * 274877906944 = (134396573349 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082P07LogY * q11EdgeS003G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P07LogY) * q11EdgeS003G002082P07LogP6) / ((1 : Rat) - (q11EdgeS003G002082P07LogY ^ 2))))) + ((q11EdgeS003G002082P07LogUp - q11EdgeS003G002082P07LogDown) / q11EdgeS003G002082P07LogDown)) + ((q11EdgeS003G002082P07LogK : Rat) * L2.hi))) = q11EdgeS003G002082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082P07LogValue : QI := ⟨((537586293393 : Rat) / 1099511627776), ((134396573349 : Rat) / 274877906944)⟩
theorem q11EdgeS003G002082P07LogValue_exact : logI q11EdgeS003G002082P07LogArgument = q11EdgeS003G002082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P07LogArgument q11EdgeS003G002082P07LogK q11EdgeS003G002082P07LogPositive q11EdgeS003G002082P07LogValue q11EdgeS003G002082P07LogK_exact q11EdgeS003G002082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P07LogArgument = N3.frac (648305169142320422960377060897380176816729) (397593306523398349294263254051385656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397593306523398349294263254051385656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397593306523398349294263254051385656640624 rfl
  have hInt7 : (0 : Int) * 397593306523398349294263254051385656640625 < (648305169142320422960377060897380176816729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648305169142320422960377060897380176816728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P07LogPositive.lo = N3.frac (537586293393) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082P07LogPositive.hi = N3.frac (134396573349) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G002082P07LogValue.lo = N3.frac (537586293393) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082P07LogValue.hi = N3.frac (134396573349) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (537586293393 : Int) * 1099511627776 = (537586293393 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082P07LogPositive.lo = q11EdgeS003G002082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134396573349 : Int) * 274877906944 = (134396573349 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G002082P07LogPositive.hi = q11EdgeS003G002082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P07AtanMagnitude : Rat := ((793797635931617189723 : Rat) / 134872096193750000000)
def q11EdgeS003G002082P07AtanReduced : Rat := ((134872096193750000000 : Rat) / 793797635931617189723)
def q11EdgeS003G002082P07AtanRatio : Rat := ((-254309251156617189723 : Rat) / 3310062639920218758892)
def q11EdgeS003G002082P07AtanDown : Rat := ((-42237263931 : Rat) / 549755813888)
def q11EdgeS003G002082P07AtanUp : Rat := ((-84474527861 : Rat) / 1099511627776)
def q11EdgeS003G002082P07AtanIndex : Nat := 1
theorem q11EdgeS003G002082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P07AtanArgument = q11EdgeS003G002082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P07AtanArgument = N3.frac (793797635931617189723) (134872096193750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (134872096193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134872096193749999999 rfl
  have hInt5 : (0 : Int) * 134872096193750000000 ≤ (793797635931617189723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793797635931617189723 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P07AtanMagnitude = N3.frac (793797635931617189723) (134872096193750000000) := rfl
  have hInt8 : (134872096193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134872096193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793797635931617189723 : Int) * 134872096193750000000 = (793797635931617189723 : Int) * 134872096193750000000 := rfl
  have hBridge11 : q11EdgeS003G002082P07AtanArgument = q11EdgeS003G002082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P07AtanMagnitude = q11EdgeS003G002082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P07AtanMagnitude = N3.frac (793797635931617189723) (134872096193750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (134872096193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134872096193749999999 rfl
  have hInt5 : (1 : Int) * 134872096193750000000 < (793797635931617189723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658925539737867189722 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (134872096193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 134872096193750000000 * (793797635931617189723 : Int) = (134872096193750000000 : Int) * 1 * (793797635931617189723 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P07AtanMagnitude) = N3.frac (134872096193750000000) (793797635931617189723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P07AtanReduced = N3.frac (134872096193750000000) (793797635931617189723) := rfl
  have hInt14 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (134872096193750000000 : Int) * 793797635931617189723 = (134872096193750000000 : Int) * 793797635931617189723 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P07AtanMagnitude) = q11EdgeS003G002082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P07AtanIndex_exact : atIdx q11EdgeS003G002082P07AtanReduced = q11EdgeS003G002082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P07AtanReduced = N3.frac (134872096193750000000) (793797635931617189723) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (793797635931617189723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793797635931617189722 rfl
  have hInt12 : (1 : Int) * 793797635931617189723 ≤ (134872096193750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285179133618382810277 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G002082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (793797635931617189723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793797635931617189722 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (134872096193750000000 : Int) * 8 < (3 : Int) * 793797635931617189723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1302416138244851569168 rfl
  have hBridge25 : q11EdgeS003G002082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G002082P07AtanIndex]
theorem q11EdgeS003G002082P07AtanRatio_exact : (q11EdgeS003G002082P07AtanReduced - (q11EdgeS003G002082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P07AtanReduced * ((q11EdgeS003G002082P07AtanIndex : Rat) / 4)) = q11EdgeS003G002082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P07AtanReduced = N3.frac (134872096193750000000) (793797635931617189723) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G002082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G002082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3175190543726468758892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((134872096193750000000 : Int) * 4 - (1 : Int) * 793797635931617189723) * (3175190543726468758892 : Int) = (-254309251156617189723 : Int) * 793797635931617189723 * 4 := rfl
  have hBridge16 : (q11EdgeS003G002082P07AtanReduced - ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-254309251156617189723) (3175190543726468758892) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134872096193750000000 : Int) * (1 : Int) * (793797635931617189723 : Int) = (33718024048437500000 : Int) * 793797635931617189723 * 4 := rfl
  have hBridge22 : (q11EdgeS003G002082P07AtanReduced * ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (33718024048437500000) (793797635931617189723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 793797635931617189723 + (33718024048437500000 : Int) * 1) * (793797635931617189723 : Int) = (827515659980054689723 : Int) * 1 * 793797635931617189723 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P07AtanReduced * ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (827515659980054689723) (793797635931617189723) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3175190543726468758892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (793797635931617189723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3310062639920218758892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (827515659980054689723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-254309251156617189723 : Int) * 793797635931617189723 * (3310062639920218758892 : Int) = (-254309251156617189723 : Int) * 3175190543726468758892 * (827515659980054689723 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P07AtanReduced - ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P07AtanReduced * ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-254309251156617189723) (3310062639920218758892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P07AtanRatio = N3.frac (-254309251156617189723) (3310062639920218758892) := rfl
  have hInt35 : (3310062639920218758892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3310062639920218758892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-254309251156617189723 : Int) * 3310062639920218758892 = (-254309251156617189723 : Int) * 3310062639920218758892 := rfl
  have hBridge38 : ((q11EdgeS003G002082P07AtanReduced - ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P07AtanReduced * ((q11EdgeS003G002082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P07AtanDown_exact : rdn q11EdgeS003G002082P07AtanRatio = q11EdgeS003G002082P07AtanDown := by
  have hBridge1 : q11EdgeS003G002082P07AtanRatio = N3.frac (-254309251156617189723) (3310062639920218758892) := rfl
  have hInt2 : 0 < (3310062639920218758892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84474527862 : Int) * 3310062639920218758892 ≤ (-254309251156617189723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3198016019118965702856 rfl
  have hInt4 : (-254309251156617189723 : Int) * 1099511627776 < ((-84474527862 : Int)+1) * 3310062639920218758892 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112046620801253056035 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P07AtanRatio) = N3.frac (-84474527862) 1099511627776 := root129_rdn_cert (-84474527862 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84474527862 : Int) * 549755813888 = (-42237263931 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P07AtanRatio) = q11EdgeS003G002082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P07AtanUp_exact : rup q11EdgeS003G002082P07AtanRatio = q11EdgeS003G002082P07AtanUp := by
  have hBridge1 : q11EdgeS003G002082P07AtanRatio = N3.frac (-254309251156617189723) (3310062639920218758892) := rfl
  have hInt2 : 0 < (3310062639920218758892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84474527861 : Int)-1) * 3310062639920218758892 < (-254309251156617189723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3198016019118965702855 rfl
  have hInt4 : (-254309251156617189723 : Int) * 1099511627776 ≤ (-84474527861 : Int) * 3310062639920218758892 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112046620801253056036 rfl
  have hBridge5 : (rup q11EdgeS003G002082P07AtanRatio) = N3.frac (-84474527861) 1099511627776 := root129_rup_cert (-84474527861 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P07AtanUp = N3.frac (-84474527861) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84474527861 : Int) * 1099511627776 = (-84474527861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P07AtanRatio) = q11EdgeS003G002082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P07AtanH0 : Rat := ((968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G002082P07AtanH1 : Rat := ((3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G002082P07AtanH2 : Rat := ((2116816232568542063986394142001356616322359257542381373815327896863225413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G002082P07AtanH3 : Rat := ((1000191696641309647967880971707783479492153722391 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G002082P07AtanH4 : Rat := ((3308490125760837648287135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G002082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P07AtanP1 : Rat := ((1783986464376953572761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G002082P07AtanP2 : Rat := ((3182607705080183438866220210225282521163121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G002082P07AtanP3 : Rat := ((5677729067284846634700970519147023343691006151037188054223347081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G002082P07AtanP4 : Rat := ((10128991804435751885704487194447820749103378179633676246813244448092432061242690460641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G002082P07AtanP5 : Rat := ((18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G002082P07AtanP6 : Rat := ((32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G002082P07AtanH6_exact : hsum (-q11EdgeS003G002082P07AtanDown ^ 2) 6 0 = q11EdgeS003G002082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge8 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (-1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P07AtanH5_exact : hsum (-q11EdgeS003G002082P07AtanDown ^ 2) 5 1 = q11EdgeS003G002082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge8 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (-1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1783986464376953572761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH6)) = q11EdgeS003G002082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P07AtanDown ^ 2) 5 0 q11EdgeS003G002082P07AtanH6 q11EdgeS003G002082P07AtanH5 q11EdgeS003G002082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36100267148f7821 : q11EdgeS003G002082P07AtanH4 = N3.frac (3308490125760837648287135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanH4_exact : hsum (-q11EdgeS003G002082P07AtanDown ^ 2) 4 2 = q11EdgeS003G002082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge8 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (-1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P07AtanH4 = N3.frac (3308490125760837648287135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36100267148f7821
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1783986464376953572761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1783986464376953572761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH5) = N3.frac (-1783986464376953572761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1783986464376953572761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308490125760837648287135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH5)) = N3.frac (3308490125760837648287135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308490125760837648287135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308490125760837648287135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH5)) = q11EdgeS003G002082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P07AtanDown ^ 2) 4 1 q11EdgeS003G002082P07AtanH5 q11EdgeS003G002082P07AtanH4 q11EdgeS003G002082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6938bcc40e98196 : q11EdgeS003G002082P07AtanH3 = N3.frac (1000191696641309647967880971707783479492153722391) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanH3_exact : hsum (-q11EdgeS003G002082P07AtanDown ^ 2) 3 3 = q11EdgeS003G002082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge8 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (-1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P07AtanH3 = N3.frac (1000191696641309647967880971707783479492153722391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6938bcc40e98196
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P07AtanH4 = N3.frac (3308490125760837648287135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36100267148f7821
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1783986464376953572761 : Int) * (3308490125760837648287135 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-655811289098015471021764397808728074471414415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH4) = N3.frac (-655811289098015471021764397808728074471414415) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-655811289098015471021764397808728074471414415 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000191696641309647967880971707783479492153722391 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH4)) = N3.frac (1000191696641309647967880971707783479492153722391) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000191696641309647967880971707783479492153722391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000191696641309647967880971707783479492153722391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH4)) = q11EdgeS003G002082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P07AtanDown ^ 2) 3 2 q11EdgeS003G002082P07AtanH4 q11EdgeS003G002082P07AtanH3 q11EdgeS003G002082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d3b6b1663569f885 : q11EdgeS003G002082P07AtanH2 = N3.frac (2116816232568542063986394142001356616322359257542381373815327896863225413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanH2_exact : hsum (-q11EdgeS003G002082P07AtanDown ^ 2) 2 4 = q11EdgeS003G002082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge8 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (-1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P07AtanH2 = N3.frac (2116816232568542063986394142001356616322359257542381373815327896863225413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3b6b1663569f885
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P07AtanH3 = N3.frac (1000191696641309647967880971707783479492153722391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6938bcc40e98196
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1783986464376953572761 : Int) * (1000191696641309647967880971707783479492153722391 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1784328448590316508702132715993444606516461177219537034945912813391551 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH3) = N3.frac (-1784328448590316508702132715993444606516461177219537034945912813391551) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1784328448590316508702132715993444606516461177219537034945912813391551 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2116816232568542063986394142001356616322359257542381373815327896863225413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH3)) = N3.frac (2116816232568542063986394142001356616322359257542381373815327896863225413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2116816232568542063986394142001356616322359257542381373815327896863225413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2116816232568542063986394142001356616322359257542381373815327896863225413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH3)) = q11EdgeS003G002082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P07AtanDown ^ 2) 2 3 q11EdgeS003G002082P07AtanH3 q11EdgeS003G002082P07AtanH2 q11EdgeS003G002082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a382d8aec9b4165d : q11EdgeS003G002082P07AtanH1 = N3.frac (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanH1_exact : hsum (-q11EdgeS003G002082P07AtanDown ^ 2) 1 5 = q11EdgeS003G002082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge8 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (-1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P07AtanH1 = N3.frac (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a382d8aec9b4165d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P07AtanH2 = N3.frac (2116816232568542063986394142001356616322359257542381373815327896863225413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3b6b1663569f885
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1783986464376953572761 : Int) * (2116816232568542063986394142001356616322359257542381373815327896863225413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3776371506475696436111540848335898415076862923432277487831452998961289540720114576384439775293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH2) = N3.frac (-3776371506475696436111540848335898415076862923432277487831452998961289540720114576384439775293) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3776371506475696436111540848335898415076862923432277487831452998961289540720114576384439775293 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH2)) = N3.frac (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH2)) = q11EdgeS003G002082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P07AtanDown ^ 2) 1 4 q11EdgeS003G002082P07AtanH2 q11EdgeS003G002082P07AtanH1 q11EdgeS003G002082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75ba6f95357065b9 : q11EdgeS003G002082P07AtanH0 = N3.frac (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanH0_exact : hsum (-q11EdgeS003G002082P07AtanDown ^ 2) 0 6 = q11EdgeS003G002082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge8 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (-1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P07AtanH0 = N3.frac (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75ba6f95357065b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P07AtanH1 = N3.frac (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a382d8aec9b4165d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1783986464376953572761 : Int) * (3200995138721004089293553490249045289606493009305137997339673684017001265852631108453817006731081 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1903510666671566707239940684172249614085260804232485904182396016198223304210686308565178131461694461114189256164561547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH1) = N3.frac (-1903510666671566707239940684172249614085260804232485904182396016198223304210686308565178131461694461114189256164561547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1903510666671566707239940684172249614085260804232485904182396016198223304210686308565178131461694461114189256164561547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH1)) = N3.frac (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P07AtanDown ^ 2)) * q11EdgeS003G002082P07AtanH1)) = q11EdgeS003G002082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P07AtanDown ^ 2) 0 5 q11EdgeS003G002082P07AtanH1 q11EdgeS003G002082P07AtanH0 q11EdgeS003G002082P07AtanH1_exact hBridge33
theorem q11EdgeS003G002082P07AtanP0_exact : (q11EdgeS003G002082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_99f13b8d50a16bb9 : q11EdgeS003G002082P07AtanP1 = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanP1_exact : (q11EdgeS003G002082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P07AtanP1 = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_99f13b8d50a16bb9
  have hBridge2 : q11EdgeS003G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge10 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1783986464376953572761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07AtanP0 * (q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1783986464376953572761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1783986464376953572761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P07AtanP0 * (q11EdgeS003G002082P07AtanDown ^ 2)) = q11EdgeS003G002082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07AtanDown ^ 2) 0 q11EdgeS003G002082P07AtanP0 q11EdgeS003G002082P07AtanP1 q11EdgeS003G002082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b12fe6a41e4d8fb : q11EdgeS003G002082P07AtanP2 = N3.frac (3182607705080183438866220210225282521163121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanP2_exact : (q11EdgeS003G002082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P07AtanP2 = N3.frac (3182607705080183438866220210225282521163121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b12fe6a41e4d8fb
  have hBridge2 : q11EdgeS003G002082P07AtanP1 = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_99f13b8d50a16bb9
  have hBridge3 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge10 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1783986464376953572761 : Int) * (1783986464376953572761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3182607705080183438866220210225282521163121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07AtanP1 * (q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (3182607705080183438866220210225282521163121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3182607705080183438866220210225282521163121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3182607705080183438866220210225282521163121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P07AtanP1 * (q11EdgeS003G002082P07AtanDown ^ 2)) = q11EdgeS003G002082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07AtanDown ^ 2) 1 q11EdgeS003G002082P07AtanP1 q11EdgeS003G002082P07AtanP2 q11EdgeS003G002082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_260937bc9ad88325 : q11EdgeS003G002082P07AtanP3 = N3.frac (5677729067284846634700970519147023343691006151037188054223347081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanP3_exact : (q11EdgeS003G002082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P07AtanP3 = N3.frac (5677729067284846634700970519147023343691006151037188054223347081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_260937bc9ad88325
  have hBridge2 : q11EdgeS003G002082P07AtanP2 = N3.frac (3182607705080183438866220210225282521163121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b12fe6a41e4d8fb
  have hBridge3 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge10 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3182607705080183438866220210225282521163121 : Int) * (1783986464376953572761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5677729067284846634700970519147023343691006151037188054223347081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07AtanP2 * (q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (5677729067284846634700970519147023343691006151037188054223347081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5677729067284846634700970519147023343691006151037188054223347081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5677729067284846634700970519147023343691006151037188054223347081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P07AtanP2 * (q11EdgeS003G002082P07AtanDown ^ 2)) = q11EdgeS003G002082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07AtanDown ^ 2) 2 q11EdgeS003G002082P07AtanP2 q11EdgeS003G002082P07AtanP3 q11EdgeS003G002082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5acb69c49b573f08 : q11EdgeS003G002082P07AtanP4 = N3.frac (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanP4_exact : (q11EdgeS003G002082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P07AtanP4 = N3.frac (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5acb69c49b573f08
  have hBridge2 : q11EdgeS003G002082P07AtanP3 = N3.frac (5677729067284846634700970519147023343691006151037188054223347081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_260937bc9ad88325
  have hBridge3 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge10 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5677729067284846634700970519147023343691006151037188054223347081 : Int) * (1783986464376953572761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07AtanP3 * (q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P07AtanP3 * (q11EdgeS003G002082P07AtanDown ^ 2)) = q11EdgeS003G002082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07AtanDown ^ 2) 3 q11EdgeS003G002082P07AtanP3 q11EdgeS003G002082P07AtanP4 q11EdgeS003G002082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_90b95df9ebcb820c : q11EdgeS003G002082P07AtanP5 = N3.frac (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanP5_exact : (q11EdgeS003G002082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P07AtanP5 = N3.frac (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_90b95df9ebcb820c
  have hBridge2 : q11EdgeS003G002082P07AtanP4 = N3.frac (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5acb69c49b573f08
  have hBridge3 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge10 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10128991804435751885704487194447820749103378179633676246813244448092432061242690460641 : Int) * (1783986464376953572761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07AtanP4 * (q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P07AtanP4 * (q11EdgeS003G002082P07AtanDown ^ 2)) = q11EdgeS003G002082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07AtanDown ^ 2) 4 q11EdgeS003G002082P07AtanP4 q11EdgeS003G002082P07AtanP5 q11EdgeS003G002082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ced63097c93222e : q11EdgeS003G002082P07AtanP6 = N3.frac (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanP6_exact : (q11EdgeS003G002082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P07AtanP6 = N3.frac (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ced63097c93222e
  have hBridge2 : q11EdgeS003G002082P07AtanP5 = N3.frac (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_90b95df9ebcb820c
  have hBridge3 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42237263931 : Int) * (-42237263931 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783986464376953572761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P07AtanDown ^ 2) = (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanDown) := pow_two q11EdgeS003G002082P07AtanDown
  have hBridge10 : (q11EdgeS003G002082P07AtanDown ^ 2) = N3.frac (1783986464376953572761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18069984276898476170908225139953897540095246163104464695020593938749083153539068677376564490058637800199801 : Int) * (1783986464376953572761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P07AtanP5 * (q11EdgeS003G002082P07AtanDown ^ 2)) = N3.frac (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P07AtanP5 * (q11EdgeS003G002082P07AtanDown ^ 2)) = q11EdgeS003G002082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P07AtanDown ^ 2) 5 q11EdgeS003G002082P07AtanP5 q11EdgeS003G002082P07AtanP6 q11EdgeS003G002082P07AtanP5_exact hBridge19
def q11EdgeS003G002082P07AtanSeries : QI := ⟨((-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211 : Rat) / (5005 * 2 ^ 507)), ((-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G002082P07AtanShifted : QI := ⟨((33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533 : Rat) / (477313995361328125 * 2 ^ 507)), ((33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G002082P07AtanPositive : QI := ⟨((280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909 : Rat) / (477313995361328125 * 2 ^ 507)), ((280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G002082P07AtanValue : QI := ⟨((1542060841839 : Rat) / 1099511627776), ((1542060841841 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_23ca2ed033481d65 : q11EdgeS003G002082P07AtanSeries.lo = N3.frac (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c40f2ac6a229e798 : q11EdgeS003G002082P07AtanSeries.hi = N3.frac (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanSeries_exact : atser q11EdgeS003G002082P07AtanRatio = q11EdgeS003G002082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P07AtanRatio q11EdgeS003G002082P07AtanDown q11EdgeS003G002082P07AtanUp q11EdgeS003G002082P07AtanH0 q11EdgeS003G002082P07AtanP6 q11EdgeS003G002082P07AtanSeries
    q11EdgeS003G002082P07AtanDown_exact q11EdgeS003G002082P07AtanUp_exact q11EdgeS003G002082P07AtanH0_exact q11EdgeS003G002082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P07AtanDown = N3.frac (-42237263931) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082P07AtanUp = N3.frac (-84474527861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P07AtanH0 = N3.frac (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75ba6f95357065b9
  have hBridge7 : q11EdgeS003G002082P07AtanP6 = N3.frac (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ced63097c93222e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42237263931 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42237263930 rfl
  have hBridge11 : q11EdgeS003G002082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-42237263931 : Int) * (968961922012488401083315607383366394543079514820036119994063553464416361145480583156682342388902626928361124424995384693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-40926300439130511274632187629622818705591927616973291567142448460864283262576276878624585221807389299032416641618460676735118408183 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanH0) = N3.frac (-40926300439130511274632187629622818705591927616973291567142448460864283262576276878624585221807389299032416641618460676735118408183) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G002082P07AtanDown) = N3.frac (42237263931) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42237263931) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42237263931 : Int) * (32236607361491254524038799944642737112319797350292133523296632694027210570007820309445802740421315238934709064667824666591220561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1361586093367323643080124577346383476915300072360723303576572812301190860141133259144084462687338173885037634041073057286445460922390885291 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G002082P07AtanDown) * q11EdgeS003G002082P07AtanP6) = N3.frac (1361586093367323643080124577346383476915300072360723303576572812301190860141133259144084462687338173885037634041073057286445460922390885291) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1361586093367323643080124577346383476915300072360723303576572812301190860141133259144084462687338173885037634041073057286445460922390885291 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1361586093367323643080124577346383476915300072360723303576572812301190860141133259144084462687338173885037634041073057286445460922390885291 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G002082P07AtanDown) * q11EdgeS003G002082P07AtanP6) / (13 : Rat)) = N3.frac (1361586093367323643080124577346383476915300072360723303576572812301190860141133259144084462687338173885037634041073057286445460922390885291) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-40926300439130511274632187629622818705591927616973291567142448460864283262576276878624585221807389299032416641618460676735118408183 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1361586093367323643080124577346383476915300072360723303576572812301190860141133259144084462687338173885037634041073057286445460922390885291 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanH0) - (((-q11EdgeS003G002082P07AtanDown) * q11EdgeS003G002082P07AtanP6) / (13 : Rat))) = N3.frac (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-40926300439130511274632187629622818705591927616973291567142448460864283262576276878624585221807389299032416641618460676735118408183 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1361586093367323643080124577346383476915300072360723303576572812301190860141133259144084462687338173885037634041073057286445460922390885291 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-160799799232053312362427102806525540978531944661655668380722489477636357361965978316025693451020336434419768099917303804929914487230846868668180980051037141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanH0) + (((-q11EdgeS003G002082P07AtanDown) * q11EdgeS003G002082P07AtanP6) / (13 : Rat))) = N3.frac (-160799799232053312362427102806525540978531944661655668380722489477636357361965978316025693451020336434419768099917303804929914487230846868668180980051037141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-84474527861 : Int) * 549755813888 - (-42237263931 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G002082P07AtanUp - q11EdgeS003G002082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-160799799232053312362427102806525540978531944661655668380722489477636357361965978316025693451020336434419768099917303804929914487230846868668180980051037141 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanH0) + (((-q11EdgeS003G002082P07AtanDown) * q11EdgeS003G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P07AtanUp - q11EdgeS003G002082P07AtanDown)) = N3.frac (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G002082P07AtanSeries.lo = N3.frac (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23ca2ed033481d65
  have hBridge53 : q11EdgeS003G002082P07AtanSeries.hi = N3.frac (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c40f2ac6a229e798
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanH0) - (((-q11EdgeS003G002082P07AtanDown) * q11EdgeS003G002082P07AtanP6) / (13 : Rat))) = q11EdgeS003G002082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G002082P07AtanDown * q11EdgeS003G002082P07AtanH0) + (((-q11EdgeS003G002082P07AtanDown) * q11EdgeS003G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P07AtanUp - q11EdgeS003G002082P07AtanDown)) = q11EdgeS003G002082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b26acb9d2bf92ae6 : q11EdgeS003G002082P07AtanShifted.lo = N3.frac (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67604b0a48db26c3 : q11EdgeS003G002082P07AtanShifted.hi = N3.frac (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanShifted_exact : atanS q11EdgeS003G002082P07AtanReduced = q11EdgeS003G002082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P07AtanReduced q11EdgeS003G002082P07AtanRatio q11EdgeS003G002082P07AtanIndex q11EdgeS003G002082P07AtanSeries q11EdgeS003G002082P07AtanShifted
    q11EdgeS003G002082P07AtanIndex_exact q11EdgeS003G002082P07AtanRatio_exact q11EdgeS003G002082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G002082P07AtanSeries.lo = N3.frac (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23ca2ed033481d65
  have hBridge9 : q11EdgeS003G002082P07AtanSeries.hi = N3.frac (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c40f2ac6a229e798
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-160799799232054360783718995645730712674456501376932893161778207234580111323031450232988002123629877379456037350311195283908126113484957431673091221032711211 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G002082P07AtanSeries.lo) = N3.frac (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-160799799230146042892904209603636759956179064124513122762553766258636103384558143165538275613044001956168696650252394894985744547339279837628772060622572501 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G002082P07AtanSeries.hi) = N3.frac (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G002082P07AtanShifted.lo = N3.frac (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b26acb9d2bf92ae6
  have hBridge21 : q11EdgeS003G002082P07AtanShifted.hi = N3.frac (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67604b0a48db26c3
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G002082P07AtanSeries.lo) = q11EdgeS003G002082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G002082P07AtanSeries.hi) = q11EdgeS003G002082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G002082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_16a87e9c37d3c7fc : q11EdgeS003G002082P07AtanPositive.lo = N3.frac (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfb1aed76ecf3fd4 : q11EdgeS003G002082P07AtanPositive.hi = N3.frac (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P07AtanPositive_exact : atanP q11EdgeS003G002082P07AtanMagnitude = q11EdgeS003G002082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P07AtanMagnitude q11EdgeS003G002082P07AtanReduced q11EdgeS003G002082P07AtanShifted q11EdgeS003G002082P07AtanPositive
    q11EdgeS003G002082P07AtanReduced_exact q11EdgeS003G002082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P07AtanMagnitude = N3.frac (793797635931617189723) (134872096193750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (134872096193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134872096193749999999 rfl
  have hInt7 : (1 : Int) * 134872096193750000000 < (793797635931617189723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658925539737867189722 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082P07AtanShifted.lo = N3.frac (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b26acb9d2bf92ae6
  have hBridge24 : q11EdgeS003G002082P07AtanShifted.hi = N3.frac (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67604b0a48db26c3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (33658635227804031183763056121455043947583211422856492116345756217729738899896363903313627347010632431446552899241946051092180382360669038829858500923552910391770534538811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P07AtanShifted.hi) = N3.frac (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (33658635227622039807362211932747776055366725736824098027507505094616291139129146397709461237806983212222750618438824973802916689811474916341168215538683263707947065774533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P07AtanShifted.lo) = N3.frac (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P07AtanPositive.lo = N3.frac (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16a87e9c37d3c7fc
  have hBridge46 : q11EdgeS003G002082P07AtanPositive.hi = N3.frac (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfb1aed76ecf3fd4
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P07AtanShifted.hi) = q11EdgeS003G002082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P07AtanShifted.lo) = q11EdgeS003G002082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P07AtanValue_exact : atanI q11EdgeS003G002082P07AtanArgument = q11EdgeS003G002082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P07AtanArgument q11EdgeS003G002082P07AtanMagnitude q11EdgeS003G002082P07AtanPositive q11EdgeS003G002082P07AtanValue
    q11EdgeS003G002082P07AtanMagnitude_exact q11EdgeS003G002082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P07AtanArgument = N3.frac (793797635931617189723) (134872096193750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (134872096193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134872096193749999999 rfl
  have hInt7 : (0 : Int) * 134872096193750000000 ≤ (793797635931617189723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793797635931617189723 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P07AtanPositive.lo = N3.frac (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16a87e9c37d3c7fc
  have hBridge10 : q11EdgeS003G002082P07AtanPositive.hi = N3.frac (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfb1aed76ecf3fd4
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1542060841839 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187458276938014503593064227716798498190952018878541914734966480243928134052643905616696581147483997023654762009992190893674818422860356512448038656880772440225656428560384 rfl
  have hInt13 : (280487591151054705388135932429236666894016083470968466622366569176592867900568882035930702455776468147528555960320948567102117787394811855906249517449588150582146019987909 : Int) * 1099511627776 < ((1542060841839 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12533422189429222718166417212670908020526172533146797073674551217511681023105559070690709039175552616728390505369602995499160691057568197414135178383227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P07AtanPositive.lo) = N3.frac (1542060841839) 1099511627776 := root129_rdn_cert (1542060841839 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1542060841841 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187568213417723676714430272071479021192031456829591805744804367707811136805130118239874812376847916441431263291327202440221246106719673234456490361543371359772639003410431 rfl
  have hInt17 : (280487591151236696765536735113581153417788722381648207742262211256764759220379304698842067640358864690189294692057367392593297242520814947840809698404047420815280357928507 : Int) * 1099511627776 ≤ (1542060841841 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12423485709720049596800372857990385019446734582096906063836663753628678270619346447512477809811633198951889224034591448952733007198251475405683473720628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G002082P07AtanPositive.hi) = N3.frac (1542060841841) 1099511627776 := root129_rup_cert (1542060841841 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P07AtanValue.lo = N3.frac (1542060841839) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G002082P07AtanValue.hi = N3.frac (1542060841841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542060841839 : Int) * 1099511627776 = (1542060841839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P07AtanPositive.lo) = q11EdgeS003G002082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542060841841 : Int) * 1099511627776 = (1542060841841 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P07AtanPositive.hi) = q11EdgeS003G002082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P07 : EV := ⟨⟨((-715948593965 : Rat) / 1099511627776), ((-357974296981 : Rat) / 549755813888)⟩, ⟨((537586293393 : Rat) / 2199023255552), ((134396573349 : Rat) / 549755813888)⟩, ⟨((1542060841839 : Rat) / 1099511627776), ((1542060841841 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082P07AtU_exact : edge q11EdgeS003G002082P07U q11EdgeS003G002082Y = q11EdgeS003G002082P07 := by
  refine q11Edge082_exact q11EdgeS003G002082P07U q11EdgeS003G002082Y q11EdgeS003G002082P07LogArgument q11EdgeS003G002082P07AtanArgument q11EdgeS003G002082P07LogValue q11EdgeS003G002082P07AtanValue q11EdgeS003G002082P07
    q11EdgeS003G002082P07LogArgument_exact q11EdgeS003G002082P07AtanArgument_exact q11EdgeS003G002082P07LogValue_exact q11EdgeS003G002082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P07U = N3.frac (793797635931617189723) (630550003190388025625) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (630550003190388025625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630550003190388025624 rfl
  have hInt18 : (0 : Int) * 630550003190388025625 ≤ (793797635931617189723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793797635931617189723 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P07LogValue.lo = N3.frac (537586293393) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082P07LogValue.hi = N3.frac (134396573349) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (537586293393 : Int) * (2199023255552 : Int) = (537586293393 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.lo) = N3.frac (537586293393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (134396573349 : Int) * (549755813888 : Int) = (134396573349 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.hi) = N3.frac (134396573349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P07AtanValue.lo = N3.frac (1542060841839) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G002082P07AtanValue.hi = N3.frac (1542060841841) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((537586293393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661436962159 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1661436962159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386594120804051062584005099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (793797635931617189723 : Int) * (-1661436962159 : Int) * (1386594120804051062584005099520000 : Int) = (-1318844732811221927553485874691957 : Int) * 630550003190388025625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1318844732811221927553485874691957) (1386594120804051062584005099520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (1542060841839 : Int) * (8666213255025319141150031872 : Int) = (2599762227464058908128828125 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.lo) = N3.frac (2599762227464058908128828125) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386594120804051062584005099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386594120804051062584005099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1318844732811221927553485874691957 : Int) * 8666213255025319141150031872 + (2599762227464058908128828125 : Int) * 1386594120804051062584005099520000) * (1386594120804051062584005099520000 : Int) = (-902882776416972502252873374691957 : Int) * 1386594120804051062584005099520000 * 8666213255025319141150031872 := rfl
  have hBridge57 : ((q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.lo)) = N3.frac (-902882776416972502252873374691957) (1386594120804051062584005099520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((134396573349 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-415359240539 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.hi) - (1 : Rat)) = N3.frac (-415359240539) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630550003190388025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346648530201012765646001274880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (793797635931617189723 : Int) * (-415359240539 : Int) * (346648530201012765646001274880000 : Int) = (-329711183202210133661422755780697 : Int) * 630550003190388025625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.hi) - (1 : Rat))) = N3.frac (-329711183202210133661422755780697) (346648530201012765646001274880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1542060841841 : Int) * (8666213255025319141150031872 : Int) = (2599762227467430710533671875 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.hi) = N3.frac (2599762227467430710533671875) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346648530201012765646001274880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346648530201012765646001274880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-329711183202210133661422755780697 : Int) * 8666213255025319141150031872 + (2599762227467430710533671875 : Int) * 346648530201012765646001274880000) * (346648530201012765646001274880000 : Int) = (-225720694103512905240075880780697 : Int) * 346648530201012765646001274880000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.hi)) = N3.frac (-225720694103512905240075880780697) (346648530201012765646001274880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386594120804051062584005099520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-715948593965 : Int) * 1386594120804051062584005099520000 ≤ (-902882776416972502252873374691957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656012667194039318969892751802368 rfl
  have hInt80 : (-902882776416972502252873374691957 : Int) * 1099511627776 < ((-715948593965 : Int)+1) * 1386594120804051062584005099520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730581453610011743614112347717631 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.lo))) = N3.frac (-715948593965) 1099511627776 := root129_rdn_cert (-715948593965 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346648530201012765646001274880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-715948593962 : Int)-1) * 346648530201012765646001274880000 < (-225720694103512905240075880780697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273591842529970396700399399600127 rfl
  have hInt84 : (-225720694103512905240075880780697 : Int) * 1099511627776 ≤ (-715948593962 : Int) * 346648530201012765646001274880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73056687671042368945601875279872 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.hi))) = N3.frac (-715948593962) 1099511627776 := root129_rup_cert (-715948593962 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P07.g.lo = N3.frac (-715948593965) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-715948593965 : Int) * 1099511627776 = (-715948593965 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.lo))) = q11EdgeS003G002082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P07.g.hi = N3.frac (-357974296981) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-715948593962 : Int) * 549755813888 = (-357974296981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P07AtanValue.hi))) = q11EdgeS003G002082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P07.l.lo = N3.frac (537586293393) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (537586293393 : Int) * 2199023255552 = (537586293393 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.lo) = q11EdgeS003G002082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P07.l.hi = N3.frac (134396573349) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (134396573349 : Int) * 549755813888 = (134396573349 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P07LogValue.hi) = q11EdgeS003G002082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P07.a.lo = N3.frac (1542060841839) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1542060841839 : Int) * 1099511627776 = (1542060841839 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G002082P07AtanValue.lo = q11EdgeS003G002082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P07.a.hi = N3.frac (1542060841841) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1542060841841 : Int) * 1099511627776 = (1542060841841 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082P07AtanValue.hi = q11EdgeS003G002082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P07_exact : edge (q11EdgeS003G002082X - pinnedEdge 7) q11EdgeS003G002082Y = q11EdgeS003G002082P07 := by
  rw [q11EdgeS003G002082P07U_exact]
  exact q11EdgeS003G002082P07AtU_exact

end Li2Lean.P0.Q11Data
end
