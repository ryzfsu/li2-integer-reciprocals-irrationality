/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G033.Coordinates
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
def q11EdgeS003G033082P07U : Rat := ((191557050918962087867 : Rat) / 163042423997049805625)
def q11EdgeS003G033082P07LogArgument : Rat := ((42259752300977472458975209261875828609689 : Rat) / 26582832022833762315666373646850281640625)
def q11EdgeS003G033082P07AtanArgument : Rat := ((191557050918962087867 : Rat) / 74603274353125000000)
theorem q11EdgeS003G033082P07U_exact : q11EdgeS003G033082X - pinnedEdge 7 = q11EdgeS003G033082P07U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (36 : Int) * 1304339391976398445000) * (163042423997049805625 : Int) = (191557050918962087867 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 7) = N3.frac (191557050918962087867) (163042423997049805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P07U = N3.frac (191557050918962087867) (163042423997049805625) := rfl
  have hInt9 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (191557050918962087867 : Int) * 163042423997049805625 = (191557050918962087867 : Int) * 163042423997049805625 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 7) = q11EdgeS003G033082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P07LogArgument_exact : q11EdgeS003G033082P07U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P07LogArgument := by
  have hBridge1 : q11EdgeS003G033082P07U = N3.frac (191557050918962087867) (163042423997049805625) := rfl
  have hInt2 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (191557050918962087867 : Int) * (191557050918962087867 : Int) * (26582832022833762315666373646850281640625 : Int) = (36694103756769834071777943636875828609689 : Int) * 163042423997049805625 * 163042423997049805625 := rfl
  have hBridge6 : (q11EdgeS003G033082P07U * q11EdgeS003G033082P07U) = N3.frac (36694103756769834071777943636875828609689) (26582832022833762315666373646850281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07U ^ 2) = (q11EdgeS003G033082P07U * q11EdgeS003G033082P07U) := pow_two q11EdgeS003G033082P07U
  have hBridge8 : (q11EdgeS003G033082P07U ^ 2) = N3.frac (36694103756769834071777943636875828609689) (26582832022833762315666373646850281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((36694103756769834071777943636875828609689 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 26582832022833762315666373646850281640625) * (26582832022833762315666373646850281640625 : Int) = (42259752300977472458975209261875828609689 : Int) * 26582832022833762315666373646850281640625 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P07U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (42259752300977472458975209261875828609689) (26582832022833762315666373646850281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P07LogArgument = N3.frac (42259752300977472458975209261875828609689) (26582832022833762315666373646850281640625) := rfl
  have hInt23 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42259752300977472458975209261875828609689 : Int) * 26582832022833762315666373646850281640625 = (42259752300977472458975209261875828609689 : Int) * 26582832022833762315666373646850281640625 := rfl
  have hBridge26 : ((q11EdgeS003G033082P07U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P07AtanArgument_exact : q11EdgeS003G033082P07U / q11EdgeS003G033082Y = q11EdgeS003G033082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P07U = N3.frac (191557050918962087867) (163042423997049805625) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74603274353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (191557050918962087867 : Int) * 260867878395279689 * (74603274353125000000 : Int) = (191557050918962087867 : Int) * 163042423997049805625 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P07U / q11EdgeS003G033082Y) = N3.frac (191557050918962087867) (74603274353125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P07AtanArgument = N3.frac (191557050918962087867) (74603274353125000000) := rfl
  have hInt10 : (74603274353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74603274353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (191557050918962087867 : Int) * 74603274353125000000 = (191557050918962087867 : Int) * 74603274353125000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P07U / q11EdgeS003G033082Y) = q11EdgeS003G033082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P07LogK : Int := 1
def q11EdgeS003G033082P07LogDown : Rat := ((436983999691 : Rat) / 549755813888)
def q11EdgeS003G033082P07LogUp : Rat := ((873967999383 : Rat) / 1099511627776)
def q11EdgeS003G033082P07LogY : Rat := ((-112771814197 : Rat) / 986739813579)
theorem q11EdgeS003G033082P07LogK_exact : logRed q11EdgeS003G033082P07LogArgument = q11EdgeS003G033082P07LogK := by
  have hBridge1 : q11EdgeS003G033082P07LogArgument = N3.frac (42259752300977472458975209261875828609689) (26582832022833762315666373646850281640625) := rfl
  have hInt2 : (26582832022833762315666373646850281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6019211421605529747784927078035342753334 : Int) * 42259752300977472458975209261875828609689 + (-9568972316635358089679749549029567151573 : Int) * 26582832022833762315666373646850281640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P07LogArgument.num = (42259752300977472458975209261875828609689 : Int) ∧ q11EdgeS003G033082P07LogArgument.den = (26582832022833762315666373646850281640625 : Nat) := N3.canonical hInt2 (6019211421605529747784927078035342753334) (-9568972316635358089679749549029567151573) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 42259752300977472458975209261875828609689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (42259752300977472458975209261875828609689 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 42259752300977472458975209261875828609689 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 26582832022833762315666373646850281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26582832022833762315666373646850281640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26582832022833762315666373646850281640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42259752300977472458975209261875828609689 : Int) * 1 * (26582832022833762315666373646850281640625 : Int) = (42259752300977472458975209261875828609689 : Int) * 26582832022833762315666373646850281640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P07LogArgument / pow2z (0 : Int)) = N3.frac (42259752300977472458975209261875828609689) (26582832022833762315666373646850281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (26582832022833762315666373646850281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26582832022833762315666373646850281640624 rfl
  have hInt41 : (4 : Int) * 26582832022833762315666373646850281640625 < (42259752300977472458975209261875828609689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20447928811597368114260133198226359266566 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G033082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42259752300977472458975209261875828609689 : Int) - (Nat.log2 26582832022833762315666373646850281640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G033082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G033082P07LogDown_exact : rdn (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK) = q11EdgeS003G033082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogArgument = N3.frac (42259752300977472458975209261875828609689) (26582832022833762315666373646850281640625) := rfl
  have hInt10 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53165664045667524631332747293700563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42259752300977472458975209261875828609689 : Int) * 1 * (53165664045667524631332747293700563281250 : Int) = (42259752300977472458975209261875828609689 : Int) * 26582832022833762315666373646850281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK) = N3.frac (42259752300977472458975209261875828609689) (53165664045667524631332747293700563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53165664045667524631332747293700563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (873967999382 : Int) * 53165664045667524631332747293700563281250 ≤ (42259752300977472458975209261875828609689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50727432499953451738067711547391462934164 rfl
  have hInt18 : (42259752300977472458975209261875828609689 : Int) * 1099511627776 < ((873967999382 : Int)+1) * 53165664045667524631332747293700563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2438231545714072893265035746309100347085 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK)) = N3.frac (873967999382) 1099511627776 := root129_rdn_cert (873967999382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P07LogDown = N3.frac (436983999691) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (873967999382 : Int) * 549755813888 = (436983999691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK)) = q11EdgeS003G033082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P07LogUp_exact : rup (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK) = q11EdgeS003G033082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogArgument = N3.frac (42259752300977472458975209261875828609689) (26582832022833762315666373646850281640625) := rfl
  have hInt10 : (26582832022833762315666373646850281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53165664045667524631332747293700563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42259752300977472458975209261875828609689 : Int) * 1 * (53165664045667524631332747293700563281250 : Int) = (42259752300977472458975209261875828609689 : Int) * 26582832022833762315666373646850281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK) = N3.frac (42259752300977472458975209261875828609689) (53165664045667524631332747293700563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53165664045667524631332747293700563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((873967999383 : Int)-1) * 53165664045667524631332747293700563281250 < (42259752300977472458975209261875828609689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50727432499953451738067711547391462934163 rfl
  have hInt18 : (42259752300977472458975209261875828609689 : Int) * 1099511627776 ≤ (873967999383 : Int) * 53165664045667524631332747293700563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2438231545714072893265035746309100347086 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK)) = N3.frac (873967999383) 1099511627776 := root129_rup_cert (873967999383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P07LogUp = N3.frac (873967999383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (873967999383 : Int) * 1099511627776 = (873967999383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P07LogArgument / pow2z q11EdgeS003G033082P07LogK)) = q11EdgeS003G033082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P07LogY_exact : logCoordinate q11EdgeS003G033082P07LogDown = q11EdgeS003G033082P07LogY := by
  have hBridge1 : q11EdgeS003G033082P07LogDown = N3.frac (436983999691) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436983999691 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-112771814197 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P07LogDown - (1 : Rat)) = N3.frac (-112771814197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436983999691 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (986739813579 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P07LogDown + (1 : Rat)) = N3.frac (986739813579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-112771814197 : Int) * 549755813888 * (986739813579 : Int) = (-112771814197 : Int) * 549755813888 * (986739813579 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P07LogDown - (1 : Rat)) / (q11EdgeS003G033082P07LogDown + (1 : Rat))) = N3.frac (-112771814197) (986739813579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P07LogDown = ((q11EdgeS003G033082P07LogDown - (1 : Rat)) / (q11EdgeS003G033082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P07LogDown = N3.frac (-112771814197) (986739813579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt23 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-112771814197 : Int) * 986739813579 = (-112771814197 : Int) * 986739813579 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P07LogDown = q11EdgeS003G033082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P07LogH0 : Rat := ((16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252 : Rat) / 16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685)
def q11EdgeS003G033082P07LogH1 : Rat := ((5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463 : Rat) / 16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285)
def q11EdgeS003G033082P07LogH2 : Rat := ((3416344128528108791308638327007524092798266160899734461391941218652982752 : Rat) / 16922220323955118785967829524899499854501008066521318896810796866963282885)
def q11EdgeS003G033082P07LogH3 : Rat := ((3511708446729059247065484353660893912428101551405 : Rat) / 24332127157988817446103638641566024242900670806079)
def q11EdgeS003G033082P07LogH4 : Rat := ((400913607237654096943516 : Rat) / 3570070018907038800227217)
def q11EdgeS003G033082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P07LogP1 : Rat := ((12717482077282690754809 : Rat) / 973655459701919672789241)
def q11EdgeS003G033082P07LogP2 : Rat := ((161734350386006463144314032179440482156626481 : Rat) / 948004954207356523874167739281793152320805356081)
def q11EdgeS003G033082P07LogP3 : Rat := ((2056853702314996032233138216279054152968471924133228673074967497129 : Rat) / 923030199488461024689154337721790901154600439992071939826043465470724521)
def q11EdgeS003G033082P07LogP4 : Rat := ((26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361 : Rat) / 898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561)
def q11EdgeS003G033082P07LogP5 : Rat := ((332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049 : Rat) / 875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201)
def q11EdgeS003G033082P07LogP6 : Rat := ((4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641 : Rat) / 851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441)
theorem q11EdgeS003G033082P07LogH6_exact : hsum (q11EdgeS003G033082P07LogY ^ 2) 6 0 = q11EdgeS003G033082P07LogH6 := by
  have hBridge1 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt2 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge6 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge8 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P07LogH5_exact : hsum (q11EdgeS003G033082P07LogY ^ 2) 5 1 = q11EdgeS003G033082P07LogH5 := by
  have hBridge1 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt2 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge6 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge8 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12717482077282690754809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 973655459701919672789241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH6)) = q11EdgeS003G033082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 5 0 q11EdgeS003G033082P07LogH6 q11EdgeS003G033082P07LogH5 q11EdgeS003G033082P07LogH6_exact hBridge32
theorem q11EdgeS003G033082P07LogH4_exact : hsum (q11EdgeS003G033082P07LogY ^ 2) 4 2 = q11EdgeS003G033082P07LogH4 := by
  have hBridge1 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt2 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge6 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge8 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogH4 = N3.frac (400913607237654096943516) (3570070018907038800227217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10710210056721116400681651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12717482077282690754809 : Int) * (1 : Int) * (10710210056721116400681651 : Int) = (12717482077282690754809 : Int) * 973655459701919672789241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH5) = N3.frac (12717482077282690754809) (10710210056721116400681651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10710210056721116400681651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3570070018907038800227217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10710210056721116400681651 + (12717482077282690754809 : Int) * 9) * (3570070018907038800227217 : Int) = (400913607237654096943516 : Int) * 9 * 10710210056721116400681651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH5)) = N3.frac (400913607237654096943516) (3570070018907038800227217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3570070018907038800227217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3570070018907038800227217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (400913607237654096943516 : Int) * 3570070018907038800227217 = (400913607237654096943516 : Int) * 3570070018907038800227217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH5)) = q11EdgeS003G033082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 4 1 q11EdgeS003G033082P07LogH5 q11EdgeS003G033082P07LogH4 q11EdgeS003G033082P07LogH5_exact hBridge32
theorem q11EdgeS003G033082P07LogH3_exact : hsum (q11EdgeS003G033082P07LogY ^ 2) 3 3 = q11EdgeS003G033082P07LogH3 := by
  have hBridge1 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt2 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge6 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge8 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogH3 = N3.frac (3511708446729059247065484353660893912428101551405) (24332127157988817446103638641566024242900670806079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P07LogH4 = N3.frac (400913607237654096943516) (3570070018907038800227217) := rfl
  have hInt19 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3570070018907038800227217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3476018165426973920871948377366574891842952972297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12717482077282690754809 : Int) * (400913607237654096943516 : Int) * (3476018165426973920871948377366574891842952972297 : Int) = (5098611614583618027647996613474145797878368444 : Int) * 973655459701919672789241 * 3570070018907038800227217 := rfl
  have hBridge23 : ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH4) = N3.frac (5098611614583618027647996613474145797878368444) (3476018165426973920871948377366574891842952972297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3476018165426973920871948377366574891842952972297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24332127157988817446103638641566024242900670806079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3476018165426973920871948377366574891842952972297 + (5098611614583618027647996613474145797878368444 : Int) * 7) * (24332127157988817446103638641566024242900670806079 : Int) = (3511708446729059247065484353660893912428101551405 : Int) * 7 * 3476018165426973920871948377366574891842952972297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH4)) = N3.frac (3511708446729059247065484353660893912428101551405) (24332127157988817446103638641566024242900670806079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24332127157988817446103638641566024242900670806079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24332127157988817446103638641566024242900670806079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3511708446729059247065484353660893912428101551405 : Int) * 24332127157988817446103638641566024242900670806079 = (3511708446729059247065484353660893912428101551405 : Int) * 24332127157988817446103638641566024242900670806079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH4)) = q11EdgeS003G033082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 3 2 q11EdgeS003G033082P07LogH4 q11EdgeS003G033082P07LogH3 q11EdgeS003G033082P07LogH4_exact hBridge32
theorem q11EdgeS003G033082P07LogH2_exact : hsum (q11EdgeS003G033082P07LogY ^ 2) 2 4 = q11EdgeS003G033082P07LogH2 := by
  have hBridge1 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt2 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge6 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge8 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogH2 = N3.frac (3416344128528108791308638327007524092798266160899734461391941218652982752) (16922220323955118785967829524899499854501008066521318896810796866963282885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P07LogH3 = N3.frac (3511708446729059247065484353660893912428101551405) (24332127157988817446103638641566024242900670806079) := rfl
  have hInt19 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24332127157988817446103638641566024242900670806079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3384444064791023757193565904979899970900201613304263779362159373392656577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12717482077282690754809 : Int) * (3511708446729059247065484353660893912428101551405 : Int) * (3384444064791023757193565904979899970900201613304263779362159373392656577 : Int) = (6380012747417006823014484405524824379612909519094136405956369052065235 : Int) * 973655459701919672789241 * 24332127157988817446103638641566024242900670806079 := rfl
  have hBridge23 : ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH3) = N3.frac (6380012747417006823014484405524824379612909519094136405956369052065235) (3384444064791023757193565904979899970900201613304263779362159373392656577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3384444064791023757193565904979899970900201613304263779362159373392656577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16922220323955118785967829524899499854501008066521318896810796866963282885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3384444064791023757193565904979899970900201613304263779362159373392656577 + (6380012747417006823014484405524824379612909519094136405956369052065235 : Int) * 5) * (16922220323955118785967829524899499854501008066521318896810796866963282885 : Int) = (3416344128528108791308638327007524092798266160899734461391941218652982752 : Int) * 5 * 3384444064791023757193565904979899970900201613304263779362159373392656577 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH3)) = N3.frac (3416344128528108791308638327007524092798266160899734461391941218652982752) (16922220323955118785967829524899499854501008066521318896810796866963282885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16922220323955118785967829524899499854501008066521318896810796866963282885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16922220323955118785967829524899499854501008066521318896810796866963282885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3416344128528108791308638327007524092798266160899734461391941218652982752 : Int) * 16922220323955118785967829524899499854501008066521318896810796866963282885 = (3416344128528108791308638327007524092798266160899734461391941218652982752 : Int) * 16922220323955118785967829524899499854501008066521318896810796866963282885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH3)) = q11EdgeS003G033082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 2 3 q11EdgeS003G033082P07LogH3 q11EdgeS003G033082P07LogH2 q11EdgeS003G033082P07LogH3_exact hBridge32
theorem q11EdgeS003G033082P07LogH1_exact : hsum (q11EdgeS003G033082P07LogY ^ 2) 1 5 = q11EdgeS003G033082P07LogH1 := by
  have hBridge1 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt2 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge6 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge8 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogH1 = N3.frac (5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463) (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P07LogH2 = N3.frac (3416344128528108791308638327007524092798266160899734461391941218652982752) (16922220323955118785967829524899499854501008066521318896810796866963282885) := rfl
  have hInt19 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16922220323955118785967829524899499854501008066521318896810796866963282885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12717482077282690754809 : Int) * (3416344128528108791308638327007524092798266160899734461391941218652982752 : Int) * (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) = (43447295224386176844554647683381760321851378633933366028802489497915403163040906908402138054368 : Int) * 973655459701919672789241 * 16922220323955118785967829524899499854501008066521318896810796866963282885 := rfl
  have hBridge23 : ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH2) = N3.frac (43447295224386176844554647683381760321851378633933366028802489497915403163040906908402138054368) (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 + (43447295224386176844554647683381760321851378633933366028802489497915403163040906908402138054368 : Int) * 3) * (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) = (5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463 : Int) * 3 * 16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH2)) = N3.frac (5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463) (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463 : Int) * 16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 = (5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463 : Int) * 16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH2)) = q11EdgeS003G033082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 1 4 q11EdgeS003G033082P07LogH2 q11EdgeS003G033082P07LogH1 q11EdgeS003G033082P07LogH2_exact hBridge32
theorem q11EdgeS003G033082P07LogH0_exact : hsum (q11EdgeS003G033082P07LogY ^ 2) 0 6 = q11EdgeS003G033082P07LogH0 := by
  have hBridge1 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt2 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge6 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge8 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P07LogH0 = N3.frac (16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252) (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P07LogH1 = N3.frac (5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463) (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285) := rfl
  have hInt19 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12717482077282690754809 : Int) * (5535584698123615920047571523338719583031858291256639617411441992212943991128662408162196160534463 : Int) * (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) = (70398699185667399610258571225862410486456607737763025910727415089272222290075407013898590756553162818440260082327482567 : Int) * 973655459701919672789241 * 16476412208697689229609050626966013468130020737868118754147918508145085763896864503761382067440285 := rfl
  have hBridge23 : ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH1) = N3.frac (70398699185667399610258571225862410486456607737763025910727415089272222290075407013898590756553162818440260082327482567) (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 + (70398699185667399610258571225862410486456607737763025910727415089272222290075407013898590756553162818440260082327482567 : Int) * 1) * (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) = (16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252 : Int) * 1 * 16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH1)) = N3.frac (16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252) (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252 : Int) * 16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 = (16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252 : Int) * 16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P07LogY ^ 2) * q11EdgeS003G033082P07LogH1)) = q11EdgeS003G033082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 0 5 q11EdgeS003G033082P07LogH1 q11EdgeS003G033082P07LogH0 q11EdgeS003G033082P07LogH1_exact hBridge32
theorem q11EdgeS003G033082P07LogP0_exact : (q11EdgeS003G033082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P07LogP0 := by
  have hBridge1 : q11EdgeS003G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P07LogP1_exact : (q11EdgeS003G033082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P07LogP1 := by
  have hBridge1 : q11EdgeS003G033082P07LogP1 = N3.frac (12717482077282690754809) (973655459701919672789241) := rfl
  have hBridge2 : q11EdgeS003G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt4 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge8 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge10 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12717482077282690754809 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 1 * 973655459701919672789241 := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogP0 * (q11EdgeS003G033082P07LogY ^ 2)) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12717482077282690754809 : Int) * 973655459701919672789241 = (12717482077282690754809 : Int) * 973655459701919672789241 := rfl
  have hBridge19 : (q11EdgeS003G033082P07LogP0 * (q11EdgeS003G033082P07LogY ^ 2)) = q11EdgeS003G033082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 0 q11EdgeS003G033082P07LogP0 q11EdgeS003G033082P07LogP1 q11EdgeS003G033082P07LogP0_exact hBridge19
theorem q11EdgeS003G033082P07LogP2_exact : (q11EdgeS003G033082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P07LogP2 := by
  have hBridge1 : q11EdgeS003G033082P07LogP2 = N3.frac (161734350386006463144314032179440482156626481) (948004954207356523874167739281793152320805356081) := rfl
  have hBridge2 : q11EdgeS003G033082P07LogP1 = N3.frac (12717482077282690754809) (973655459701919672789241) := rfl
  have hBridge3 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt4 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge8 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge10 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge9.trans hBridge8
  have hInt11 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (948004954207356523874167739281793152320805356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12717482077282690754809 : Int) * (12717482077282690754809 : Int) * (948004954207356523874167739281793152320805356081 : Int) = (161734350386006463144314032179440482156626481 : Int) * 973655459701919672789241 * 973655459701919672789241 := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogP1 * (q11EdgeS003G033082P07LogY ^ 2)) = N3.frac (161734350386006463144314032179440482156626481) (948004954207356523874167739281793152320805356081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (948004954207356523874167739281793152320805356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (948004954207356523874167739281793152320805356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161734350386006463144314032179440482156626481 : Int) * 948004954207356523874167739281793152320805356081 = (161734350386006463144314032179440482156626481 : Int) * 948004954207356523874167739281793152320805356081 := rfl
  have hBridge19 : (q11EdgeS003G033082P07LogP1 * (q11EdgeS003G033082P07LogY ^ 2)) = q11EdgeS003G033082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 1 q11EdgeS003G033082P07LogP1 q11EdgeS003G033082P07LogP2 q11EdgeS003G033082P07LogP1_exact hBridge19
theorem q11EdgeS003G033082P07LogP3_exact : (q11EdgeS003G033082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P07LogP3 := by
  have hBridge1 : q11EdgeS003G033082P07LogP3 = N3.frac (2056853702314996032233138216279054152968471924133228673074967497129) (923030199488461024689154337721790901154600439992071939826043465470724521) := rfl
  have hBridge2 : q11EdgeS003G033082P07LogP2 = N3.frac (161734350386006463144314032179440482156626481) (948004954207356523874167739281793152320805356081) := rfl
  have hBridge3 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt4 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge8 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge10 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge9.trans hBridge8
  have hInt11 : (948004954207356523874167739281793152320805356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923030199488461024689154337721790901154600439992071939826043465470724521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161734350386006463144314032179440482156626481 : Int) * (12717482077282690754809 : Int) * (923030199488461024689154337721790901154600439992071939826043465470724521 : Int) = (2056853702314996032233138216279054152968471924133228673074967497129 : Int) * 948004954207356523874167739281793152320805356081 * 973655459701919672789241 := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogP2 * (q11EdgeS003G033082P07LogY ^ 2)) = N3.frac (2056853702314996032233138216279054152968471924133228673074967497129) (923030199488461024689154337721790901154600439992071939826043465470724521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923030199488461024689154337721790901154600439992071939826043465470724521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923030199488461024689154337721790901154600439992071939826043465470724521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2056853702314996032233138216279054152968471924133228673074967497129 : Int) * 923030199488461024689154337721790901154600439992071939826043465470724521 = (2056853702314996032233138216279054152968471924133228673074967497129 : Int) * 923030199488461024689154337721790901154600439992071939826043465470724521 := rfl
  have hBridge19 : (q11EdgeS003G033082P07LogP2 * (q11EdgeS003G033082P07LogY ^ 2)) = q11EdgeS003G033082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 2 q11EdgeS003G033082P07LogP2 q11EdgeS003G033082P07LogP3 q11EdgeS003G033082P07LogP2_exact hBridge19
theorem q11EdgeS003G033082P07LogP4_exact : (q11EdgeS003G033082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P07LogP4 := by
  have hBridge1 : q11EdgeS003G033082P07LogP4 = N3.frac (26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361) (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561) := rfl
  have hBridge2 : q11EdgeS003G033082P07LogP3 = N3.frac (2056853702314996032233138216279054152968471924133228673074967497129) (923030199488461024689154337721790901154600439992071939826043465470724521) := rfl
  have hBridge3 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt4 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge8 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge10 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge9.trans hBridge8
  have hInt11 : (923030199488461024689154337721790901154600439992071939826043465470724521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2056853702314996032233138216279054152968471924133228673074967497129 : Int) * (12717482077282690754809 : Int) * (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 : Int) = (26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361 : Int) * 923030199488461024689154337721790901154600439992071939826043465470724521 * 973655459701919672789241 := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogP3 * (q11EdgeS003G033082P07LogY ^ 2)) = N3.frac (26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361) (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361 : Int) * 898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 = (26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361 : Int) * 898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 := rfl
  have hBridge19 : (q11EdgeS003G033082P07LogP3 * (q11EdgeS003G033082P07LogY ^ 2)) = q11EdgeS003G033082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 3 q11EdgeS003G033082P07LogP3 q11EdgeS003G033082P07LogP4 q11EdgeS003G033082P07LogP3_exact hBridge19
theorem q11EdgeS003G033082P07LogP5_exact : (q11EdgeS003G033082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P07LogP5 := by
  have hBridge1 : q11EdgeS003G033082P07LogP5 = N3.frac (332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049) (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201) := rfl
  have hBridge2 : q11EdgeS003G033082P07LogP4 = N3.frac (26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361) (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561) := rfl
  have hBridge3 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt4 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge8 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge10 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge9.trans hBridge8
  have hInt11 : (898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26158000094783508973890161970024446757111707751121282886185938618765370513739538550443361 : Int) * (12717482077282690754809 : Int) * (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 : Int) = (332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049 : Int) * 898713393201692139796857306925418916443455676610988295680795554989731950758010791114257203678561 * 973655459701919672789241 := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogP4 * (q11EdgeS003G033082P07LogY ^ 2)) = N3.frac (332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049) (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049 : Int) * 875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 = (332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049 : Int) * 875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 := rfl
  have hBridge19 : (q11EdgeS003G033082P07LogP4 * (q11EdgeS003G033082P07LogY ^ 2)) = q11EdgeS003G033082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 4 q11EdgeS003G033082P07LogP4 q11EdgeS003G033082P07LogP5 q11EdgeS003G033082P07LogP4_exact hBridge19
theorem q11EdgeS003G033082P07LogP6_exact : (q11EdgeS003G033082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P07LogP6 := by
  have hBridge1 : q11EdgeS003G033082P07LogP6 = N3.frac (4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641) (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441) := rfl
  have hBridge2 : q11EdgeS003G033082P07LogP5 = N3.frac (332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049) (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201) := rfl
  have hBridge3 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hInt4 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge8 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge10 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge9.trans hBridge8
  have hInt11 : (875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (332663897382968201361705039515687547845774392897697432711211996648771052404007789243713586179192984442692873049 : Int) * (12717482077282690754809 : Int) * (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 : Int) = (4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641 : Int) * 875037201998065650838041501707057567470340316424537739580785091342923248931113773608939339511288924633999200240463162201 * 973655459701919672789241 := rfl
  have hBridge15 : (q11EdgeS003G033082P07LogP5 * (q11EdgeS003G033082P07LogY ^ 2)) = N3.frac (4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641) (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641 : Int) * 851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 = (4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641 : Int) * 851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 := rfl
  have hBridge19 : (q11EdgeS003G033082P07LogP5 * (q11EdgeS003G033082P07LogY ^ 2)) = q11EdgeS003G033082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07LogY ^ 2) 5 q11EdgeS003G033082P07LogP5 q11EdgeS003G033082P07LogP6 q11EdgeS003G033082P07LogP5_exact hBridge19
def q11EdgeS003G033082P07LogPositive : QI := ⟨((509700117229 : Rat) / 1099511627776), ((254850058617 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P07LogPositive_exact : logPos q11EdgeS003G033082P07LogArgument q11EdgeS003G033082P07LogK = q11EdgeS003G033082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P07LogArgument q11EdgeS003G033082P07LogK q11EdgeS003G033082P07LogDown q11EdgeS003G033082P07LogUp q11EdgeS003G033082P07LogY q11EdgeS003G033082P07LogH0 q11EdgeS003G033082P07LogP6 q11EdgeS003G033082P07LogPositive
    q11EdgeS003G033082P07LogDown_exact q11EdgeS003G033082P07LogUp_exact q11EdgeS003G033082P07LogY_exact q11EdgeS003G033082P07LogH0_exact q11EdgeS003G033082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P07LogDown = N3.frac (436983999691) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G033082P07LogUp = N3.frac (873967999383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082P07LogY = N3.frac (-112771814197) (986739813579) := rfl
  have hBridge7 : q11EdgeS003G033082P07LogH0 = N3.frac (16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252) (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685) := rfl
  have hBridge8 : q11EdgeS003G033082P07LogP6 = N3.frac (4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641) (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436983999691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436983999690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (986739813579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 986739813578 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-112771814197 : Int) * 1 < (0 : Int) * 986739813579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112771814196 rfl
  have hBridge16 : q11EdgeS003G033082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082P07LogY) = N3.frac (112771814197) (986739813579) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-112771814197) (986739813579))
  have hInt18 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-112771814197 : Int) * (16112747402483537664974352769188584480776029075520954918225120756376198452693827923177786481796850114441758931157485456252 : Int) * (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 : Int) = (-1817063756276067885905738945257267475519512069276118809018096646955944754940387256681295726922932703805684224562357264018180316009644 : Int) * 986739813579 * 16042348703297870265364094197962722070289572467783191892314393341286926230403752516163887891040296951623318671075157973685 := rfl
  have hBridge22 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0) = N3.frac (-1817063756276067885905738945257267475519512069276118809018096646955944754940387256681295726922932703805684224562357264018180316009644) (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1817063756276067885905738945257267475519512069276118809018096646955944754940387256681295726922932703805684224562357264018180316009644 : Int) * (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 : Int) = (-3634127512552135771811477890514534951039024138552237618036193293911889509880774513362591453845865407611368449124714528036360632019288 : Int) * 1 * 15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) = N3.frac (-3634127512552135771811477890514534951039024138552237618036193293911889509880774513362591453845865407611368449124714528036360632019288) (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (840687272565895420156661891726878097757012166636560614385623141166393966850891319419035562129831514658702617313503461734189070313164642940617886799607929339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112771814197 : Int) * (4230647152726906314127305834785118649308624686559147460123125900299363929674253889941639173113302474909290781718876085259786623242641 : Int) * (840687272565895420156661891726878097757012166636560614385623141166393966850891319419035562129831514658702617313503461734189070313164642940617886799607929339 : Int) = (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277 : Int) * 986739813579 * 851984749167708154883742255618494367728429670367217497935298380285235541282187973311915737590930976850686353847319691413516491996192104670679441 := rfl
  have hBridge32 : ((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) = N3.frac (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277) (840687272565895420156661891726878097757012166636560614385623141166393966850891319419035562129831514658702617313503461734189070313164642940617886799607929339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (986739813579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-112771814197 : Int) * (-112771814197 : Int) * (973655459701919672789241 : Int) = (12717482077282690754809 : Int) * 986739813579 * 986739813579 := rfl
  have hBridge37 : (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) = N3.frac (12717482077282690754809) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082P07LogY ^ 2) = (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogY) := pow_two q11EdgeS003G033082P07LogY
  have hBridge39 : (q11EdgeS003G033082P07LogY ^ 2) = N3.frac (12717482077282690754809) (973655459701919672789241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 973655459701919672789241 - (12717482077282690754809 : Int) * 1) * (973655459701919672789241 : Int) = (960937977624636982034432 : Int) * 1 * 973655459701919672789241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2)) = N3.frac (960937977624636982034432) (973655459701919672789241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (840687272565895420156661891726878097757012166636560614385623141166393966850891319419035562129831514658702617313503461734189070313164642940617886799607929339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (973655459701919672789241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (829706565566389069047248887009090010779725227500606004056264106728684363556802660606050862313658873746186672469415189057618482026302509043348585469578313728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (960937977624636982034432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277 : Int) * 973655459701919672789241 * (829706565566389069047248887009090010779725227500606004056264106728684363556802660606050862313658873746186672469415189057618482026302509043348585469578313728 : Int) = (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277 : Int) * 840687272565895420156661891726878097757012166636560614385623141166393966850891319419035562129831514658702617313503461734189070313164642940617886799607929339 * (960937977624636982034432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))) = N3.frac (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277) (829706565566389069047248887009090010779725227500606004056264106728684363556802660606050862313658873746186672469415189057618482026302509043348585469578313728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (829706565566389069047248887009090010779725227500606004056264106728684363556802660606050862313658873746186672469415189057618482026302509043348585469578313728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277 : Int) * (414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 : Int) = (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277 : Int) * 1 * 829706565566389069047248887009090010779725227500606004056264106728684363556802660606050862313658873746186672469415189057618482026302509043348585469578313728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2)))) = N3.frac (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277) (414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G033082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G033082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((873967999383 : Int) * 549755813888 - (436983999691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G033082P07LogUp - q11EdgeS003G033082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (873967999382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436983999691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (873967999382 : Int) = (1 : Int) * 1099511627776 * (436983999691 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082P07LogUp - q11EdgeS003G033082P07LogDown) / q11EdgeS003G033082P07LogDown) = N3.frac (1) (873967999382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3634127512552135771811477890514534951039024138552237618036193293911889509880774513362591453845865407611368449124714528036360632019288 : Int) * 414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 - (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277 : Int) * 15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615) * (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) = (-5238256713539093222549299228083699585238710350032651543006814351006732199263932127260250656277126766216802068606498874605468075328859432982167070473232771859 : Int) * 15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 * 414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) = N3.frac (-5238256713539093222549299228083699585238710350032651543006814351006732199263932127260250656277126766216802068606498874605468075328859432982167070473232771859) (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5238256713539093222549299228083699585238710350032651543006814351006732199263932127260250656277126766216802068606498874605468075328859432982167070473232771859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520) * (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 : Int) = (1008723675571193826746400371979154397092357870179916875410167114046287540104568499827354639544998004620350119187332522102315549871915880592723933812174754768700277273730909 : Int) * 22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) + ((q11EdgeS003G033082P07LogK : Rat) * L2.lo)) = N3.frac (1008723675571193826746400371979154397092357870179916875410167114046287540104568499827354639544998004620350119187332522102315549871915880592723933812174754768700277273730909) (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3634127512552135771811477890514534951039024138552237618036193293911889509880774513362591453845865407611368449124714528036360632019288 : Int) * 414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 + (477097754640385760739390649804581379740431825662255540623729620771398215754508734411103020003950064729530794465045978174583387552185152499574277 : Int) * 15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615) * (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) = (-5238256713486612469538856794402366613760206398261204042183966241538121940979078323527254695491905434016367561486250487214313017729655260351426703698279601389 : Int) * 15829624168861452888153093569457931897228921671407997751211888728439940512538523959701606921816958078421595446926011398451912287668615 * 414853282783194534523624443504545005389862613750303002028132053364342181778401330303025431156829436873093336234707594528809241013151254521674292734789156864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) = N3.frac (-5238256713486612469538856794402366613760206398261204042183966241538121940979078323527254695491905434016367561486250487214313017729655260351426703698279601389) (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873967999382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5238256713486612469538856794402366613760206398261204042183966241538121940979078323527254695491905434016367561486250487214313017729655260351426703698279601389 : Int) * 873967999382 + (1 : Int) * 22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520) * (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) = (-5238256713460505185783376043665856297194939305033788956768013726230232044100342744800263935166645597735592752969761365008352164217434772042614961422203426029 : Int) * 22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 * 873967999382 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) + ((q11EdgeS003G033082P07LogUp - q11EdgeS003G033082P07LogDown) / q11EdgeS003G033082P07LogDown)) = N3.frac (-5238256713460505185783376043665856297194939305033788956768013726230232044100342744800263935166645597735592752969761365008352164217434772042614961422203426029) (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5238256713460505185783376043665856297194939305033788956768013726230232044100342744800263935166645597735592752969761365008352164217434772042614961422203426029 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520) * (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 : Int) = (1008723675578688565972621467538362216787122044583261274055114458686329541855050739111395619036069061143470590602886867102118715746810364029178384162626478327955122521039011 : Int) * 22816930553075699398799344392749975296442443756266665111547262935038819997812073166666398713625619028020133492908917699084508255723318998692086100413403627520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) + ((q11EdgeS003G033082P07LogUp - q11EdgeS003G033082P07LogDown) / q11EdgeS003G033082P07LogDown)) + ((q11EdgeS003G033082P07LogK : Rat) * L2.hi)) = N3.frac (1008723675578688565972621467538362216787122044583261274055114458686329541855050739111395619036069061143470590602886867102118715746810364029178384162626478327955122521039011) (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (509700117229 : Int) * 2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 ≤ (1008723675571193826746400371979154397092357870179916875410167114046287540104568499827354639544998004620350119187332522102315549871915880592723933812174754768700277273730909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1169375362434696231829172264483149132376909014989080271984780037299945997976971934948328429593616236821849704836391251716821737065420518944977936286652241102411279194128384 rfl
  have hInt115 : (1008723675571193826746400371979154397092357870179916875410167114046287540104568499827354639544998004620350119187332522102315549871915880592723933812174754768700277273730909 : Int) * 1099511627776 < ((509700117229 : Int)+1) * 2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006616702334638503926685622093501038563723209691502261999143200981191468245035164839040222142225421581559632484786965130074268157216562076529908677699758897588720805871615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) + ((q11EdgeS003G033082P07LogK : Rat) * L2.lo))) = N3.frac (509700117229) 1099511627776 := root129_rdn_cert (509700117229 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((509700117234 : Int)-1) * 2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 < (1008723675578688565972621467538362216787122044583261274055114458686329541855050739111395619036069061143470590602886867102118715746810364029178384162626478327955122521039011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705960029736352768380375535834617311284333448704653719030537217857564441262373715115823238066542108272849151674743695032606371633575157763494783970307528585119791407169535 rfl
  have hInt119 : (1008723675578688565972621467538362216787122044583261274055114458686329541855050739111395619036069061143470590602886867102118715746810364029178384162626478327955122521039011 : Int) * 1099511627776 ≤ (509700117234 : Int) * 2175992064769334735755857886576650170940632224680582533983923238281137466222007099787368651735841658403409337321178216846896005222637081021507844964352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1470032035032981967375482350742032859656298775975928814953386020423573024959633384671545413669299550130560185646434521814289633589061923258013060994044471414880208592830464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) + ((q11EdgeS003G033082P07LogUp - q11EdgeS003G033082P07LogDown) / q11EdgeS003G033082P07LogDown)) + ((q11EdgeS003G033082P07LogK : Rat) * L2.hi))) = N3.frac (509700117234) 1099511627776 := root129_rup_cert (509700117234 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082P07LogPositive.lo = N3.frac (509700117229) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G033082P07LogPositive.hi = N3.frac (254850058617) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (509700117229 : Int) * 1099511627776 = (509700117229 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) + ((q11EdgeS003G033082P07LogK : Rat) * L2.lo))) = q11EdgeS003G033082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (509700117234 : Int) * 549755813888 = (254850058617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082P07LogY * q11EdgeS003G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P07LogY) * q11EdgeS003G033082P07LogP6) / ((1 : Rat) - (q11EdgeS003G033082P07LogY ^ 2))))) + ((q11EdgeS003G033082P07LogUp - q11EdgeS003G033082P07LogDown) / q11EdgeS003G033082P07LogDown)) + ((q11EdgeS003G033082P07LogK : Rat) * L2.hi))) = q11EdgeS003G033082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082P07LogValue : QI := ⟨((509700117229 : Rat) / 1099511627776), ((254850058617 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P07LogValue_exact : logI q11EdgeS003G033082P07LogArgument = q11EdgeS003G033082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P07LogArgument q11EdgeS003G033082P07LogK q11EdgeS003G033082P07LogPositive q11EdgeS003G033082P07LogValue q11EdgeS003G033082P07LogK_exact q11EdgeS003G033082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P07LogArgument = N3.frac (42259752300977472458975209261875828609689) (26582832022833762315666373646850281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26582832022833762315666373646850281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26582832022833762315666373646850281640624 rfl
  have hInt7 : (0 : Int) * 26582832022833762315666373646850281640625 < (42259752300977472458975209261875828609689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42259752300977472458975209261875828609688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P07LogPositive.lo = N3.frac (509700117229) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G033082P07LogPositive.hi = N3.frac (254850058617) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082P07LogValue.lo = N3.frac (509700117229) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G033082P07LogValue.hi = N3.frac (254850058617) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (509700117229 : Int) * 1099511627776 = (509700117229 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G033082P07LogPositive.lo = q11EdgeS003G033082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (254850058617 : Int) * 549755813888 = (254850058617 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082P07LogPositive.hi = q11EdgeS003G033082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P07AtanMagnitude : Rat := ((191557050918962087867 : Rat) / 74603274353125000000)
def q11EdgeS003G033082P07AtanReduced : Rat := ((74603274353125000000 : Rat) / 191557050918962087867)
def q11EdgeS003G033082P07AtanRatio : Rat := ((-42350502212712087867 : Rat) / 457717376191049175734)
def q11EdgeS003G033082P07AtanDown : Rat := ((-101732798551 : Rat) / 1099511627776)
def q11EdgeS003G033082P07AtanUp : Rat := ((-50866399275 : Rat) / 549755813888)
def q11EdgeS003G033082P07AtanIndex : Nat := 2
theorem q11EdgeS003G033082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P07AtanArgument = q11EdgeS003G033082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P07AtanArgument = N3.frac (191557050918962087867) (74603274353125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74603274353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74603274353124999999 rfl
  have hInt5 : (0 : Int) * 74603274353125000000 ≤ (191557050918962087867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191557050918962087867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P07AtanMagnitude = N3.frac (191557050918962087867) (74603274353125000000) := rfl
  have hInt8 : (74603274353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74603274353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (191557050918962087867 : Int) * 74603274353125000000 = (191557050918962087867 : Int) * 74603274353125000000 := rfl
  have hBridge11 : q11EdgeS003G033082P07AtanArgument = q11EdgeS003G033082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P07AtanMagnitude = q11EdgeS003G033082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P07AtanMagnitude = N3.frac (191557050918962087867) (74603274353125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74603274353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74603274353124999999 rfl
  have hInt5 : (1 : Int) * 74603274353125000000 < (191557050918962087867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116953776565837087866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74603274353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74603274353125000000 * (191557050918962087867 : Int) = (74603274353125000000 : Int) * 1 * (191557050918962087867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P07AtanMagnitude) = N3.frac (74603274353125000000) (191557050918962087867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P07AtanReduced = N3.frac (74603274353125000000) (191557050918962087867) := rfl
  have hInt14 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74603274353125000000 : Int) * 191557050918962087867 = (74603274353125000000 : Int) * 191557050918962087867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P07AtanMagnitude) = q11EdgeS003G033082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P07AtanIndex_exact : atIdx q11EdgeS003G033082P07AtanReduced = q11EdgeS003G033082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P07AtanReduced = N3.frac (74603274353125000000) (191557050918962087867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (191557050918962087867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191557050918962087866 rfl
  have hInt12 : (1 : Int) * 191557050918962087867 ≤ (74603274353125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405269143906037912133 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (191557050918962087867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191557050918962087866 rfl
  have hInt24 : (3 : Int) * 191557050918962087867 ≤ (74603274353125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22155042068113736399 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (191557050918962087867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191557050918962087866 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (74603274353125000000 : Int) * 8 < (5 : Int) * 191557050918962087867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360959059769810439334 rfl
  have hBridge37 : q11EdgeS003G033082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G033082P07AtanIndex]
theorem q11EdgeS003G033082P07AtanRatio_exact : (q11EdgeS003G033082P07AtanReduced - (q11EdgeS003G033082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P07AtanReduced * ((q11EdgeS003G033082P07AtanIndex : Rat) / 4)) = q11EdgeS003G033082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P07AtanReduced = N3.frac (74603274353125000000) (191557050918962087867) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G033082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G033082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G033082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383114101837924175734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74603274353125000000 : Int) * 2 - (1 : Int) * 191557050918962087867) * (383114101837924175734 : Int) = (-42350502212712087867 : Int) * 191557050918962087867 * 2 := rfl
  have hBridge16 : (q11EdgeS003G033082P07AtanReduced - ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-42350502212712087867) (383114101837924175734) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74603274353125000000 : Int) * (1 : Int) * (191557050918962087867 : Int) = (37301637176562500000 : Int) * 191557050918962087867 * 2 := rfl
  have hBridge22 : (q11EdgeS003G033082P07AtanReduced * ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (37301637176562500000) (191557050918962087867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 191557050918962087867 + (37301637176562500000 : Int) * 1) * (191557050918962087867 : Int) = (228858688095524587867 : Int) * 1 * 191557050918962087867 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P07AtanReduced * ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (228858688095524587867) (191557050918962087867) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (383114101837924175734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (191557050918962087867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457717376191049175734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228858688095524587867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-42350502212712087867 : Int) * 191557050918962087867 * (457717376191049175734 : Int) = (-42350502212712087867 : Int) * 383114101837924175734 * (228858688095524587867 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P07AtanReduced - ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P07AtanReduced * ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-42350502212712087867) (457717376191049175734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P07AtanRatio = N3.frac (-42350502212712087867) (457717376191049175734) := rfl
  have hInt35 : (457717376191049175734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (457717376191049175734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-42350502212712087867 : Int) * 457717376191049175734 = (-42350502212712087867 : Int) * 457717376191049175734 := rfl
  have hBridge38 : ((q11EdgeS003G033082P07AtanReduced - ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P07AtanReduced * ((q11EdgeS003G033082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P07AtanDown_exact : rdn q11EdgeS003G033082P07AtanRatio = q11EdgeS003G033082P07AtanDown := by
  have hBridge1 : q11EdgeS003G033082P07AtanRatio = N3.frac (-42350502212712087867) (457717376191049175734) := rfl
  have hInt2 : 0 < (457717376191049175734 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-101732798551 : Int) * 457717376191049175734 ≤ (-42350502212712087867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306131954004909767642 rfl
  have hInt4 : (-42350502212712087867 : Int) * 1099511627776 < ((-101732798551 : Int)+1) * 457717376191049175734 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151585422186139408091 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P07AtanRatio) = N3.frac (-101732798551) 1099511627776 := root129_rdn_cert (-101732798551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101732798551 : Int) * 1099511627776 = (-101732798551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P07AtanRatio) = q11EdgeS003G033082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P07AtanUp_exact : rup q11EdgeS003G033082P07AtanRatio = q11EdgeS003G033082P07AtanUp := by
  have hBridge1 : q11EdgeS003G033082P07AtanRatio = N3.frac (-42350502212712087867) (457717376191049175734) := rfl
  have hInt2 : 0 < (457717376191049175734 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-101732798550 : Int)-1) * 457717376191049175734 < (-42350502212712087867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306131954004909767641 rfl
  have hInt4 : (-42350502212712087867 : Int) * 1099511627776 ≤ (-101732798550 : Int) * 457717376191049175734 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151585422186139408092 rfl
  have hBridge5 : (rup q11EdgeS003G033082P07AtanRatio) = N3.frac (-101732798550) 1099511627776 := root129_rup_cert (-101732798550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P07AtanUp = N3.frac (-50866399275) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101732798550 : Int) * 549755813888 = (-50866399275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P07AtanRatio) = q11EdgeS003G033082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P07AtanH0 : Rat := ((8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G033082P07AtanH1 : Rat := ((2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G033082P07AtanH2 : Rat := ((1216987199574707475067343872322349589572522409701539277219672269287399927093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G033082P07AtanH3 : Rat := ((143731997554737548437902112920036478402014129429535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G033082P07AtanH4 : Rat := ((13205037955051755792471527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G033082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P07AtanP1 : Rat := ((10349562301018347699601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082P07AtanP2 : Rat := ((107113439822660195921201501321882648535559201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082P07AtanP3 : Rat := ((1108577218721001374456436984693020336242900471866386203786499578801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082P07AtanP4 : Rat := ((11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082P07AtanP5 : Rat := ((118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082P07AtanP6 : Rat := ((1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082P07AtanH6_exact : hsum (-q11EdgeS003G033082P07AtanDown ^ 2) 6 0 = q11EdgeS003G033082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge8 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (-10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P07AtanH5_exact : hsum (-q11EdgeS003G033082P07AtanDown ^ 2) 5 1 = q11EdgeS003G033082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge8 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (-10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10349562301018347699601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH6)) = q11EdgeS003G033082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P07AtanDown ^ 2) 5 0 q11EdgeS003G033082P07AtanH6 q11EdgeS003G033082P07AtanH5 q11EdgeS003G033082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2975fccfdb182788 : q11EdgeS003G033082P07AtanH4 = N3.frac (13205037955051755792471527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanH4_exact : hsum (-q11EdgeS003G033082P07AtanDown ^ 2) 4 2 = q11EdgeS003G033082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge8 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (-10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P07AtanH4 = N3.frac (13205037955051755792471527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2975fccfdb182788
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10349562301018347699601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10349562301018347699601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH5) = N3.frac (-10349562301018347699601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10349562301018347699601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205037955051755792471527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH5)) = N3.frac (13205037955051755792471527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205037955051755792471527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205037955051755792471527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH5)) = q11EdgeS003G033082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P07AtanDown ^ 2) 4 1 q11EdgeS003G033082P07AtanH5 q11EdgeS003G033082P07AtanH4 q11EdgeS003G033082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_53bb40bf01e27f58 : q11EdgeS003G033082P07AtanH3 = N3.frac (143731997554737548437902112920036478402014129429535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanH3_exact : hsum (-q11EdgeS003G033082P07AtanDown ^ 2) 3 3 = q11EdgeS003G033082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge8 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (-10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P07AtanH3 = N3.frac (143731997554737548437902112920036478402014129429535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53bb40bf01e27f58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P07AtanH4 = N3.frac (13205037955051755792471527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2975fccfdb182788
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10349562301018347699601 : Int) * (13205037955051755792471527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-136666363003120066323240788410791506274741760727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH4) = N3.frac (-136666363003120066323240788410791506274741760727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-136666363003120066323240788410791506274741760727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143731997554737548437902112920036478402014129429535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH4)) = N3.frac (143731997554737548437902112920036478402014129429535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143731997554737548437902112920036478402014129429535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143731997554737548437902112920036478402014129429535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH4)) = q11EdgeS003G033082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P07AtanDown ^ 2) 3 2 q11EdgeS003G033082P07AtanH4 q11EdgeS003G033082P07AtanH3 q11EdgeS003G033082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9016189277e097a : q11EdgeS003G033082P07AtanH2 = N3.frac (1216987199574707475067343872322349589572522409701539277219672269287399927093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanH2_exact : hsum (-q11EdgeS003G033082P07AtanDown ^ 2) 2 4 = q11EdgeS003G033082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge8 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (-10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P07AtanH2 = N3.frac (1216987199574707475067343872322349589572522409701539277219672269287399927093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9016189277e097a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P07AtanH3 = N3.frac (143731997554737548437902112920036478402014129429535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53bb40bf01e27f58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10349562301018347699601 : Int) * (143731997554737548437902112920036478402014129429535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1487563263342573066776259138498588379184786166652932151720165641677115535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH3) = N3.frac (-1487563263342573066776259138498588379184786166652932151720165641677115535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1487563263342573066776259138498588379184786166652932151720165641677115535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216987199574707475067343872322349589572522409701539277219672269287399927093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH3)) = N3.frac (1216987199574707475067343872322349589572522409701539277219672269287399927093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216987199574707475067343872322349589572522409701539277219672269287399927093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216987199574707475067343872322349589572522409701539277219672269287399927093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH3)) = q11EdgeS003G033082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P07AtanDown ^ 2) 2 3 q11EdgeS003G033082P07AtanH3 q11EdgeS003G033082P07AtanH2 q11EdgeS003G033082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5a74da42c35f115 : q11EdgeS003G033082P07AtanH1 = N3.frac (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanH1_exact : hsum (-q11EdgeS003G033082P07AtanDown ^ 2) 1 5 = q11EdgeS003G033082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge8 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (-10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P07AtanH1 = N3.frac (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5a74da42c35f115
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P07AtanH2 = N3.frac (1216987199574707475067343872322349589572522409701539277219672269287399927093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9016189277e097a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10349562301018347699601 : Int) * (1216987199574707475067343872322349589572522409701539277219672269287399927093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12595284841540284632615938544900731454596939205432709848360552704517723629036416513189651665189893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH2) = N3.frac (-12595284841540284632615938544900731454596939205432709848360552704517723629036416513189651665189893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12595284841540284632615938544900731454596939205432709848360552704517723629036416513189651665189893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH2)) = N3.frac (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH2)) = q11EdgeS003G033082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P07AtanDown ^ 2) 1 4 q11EdgeS003G033082P07AtanH2 q11EdgeS003G033082P07AtanH1 q11EdgeS003G033082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_203b1e29ce88880d : q11EdgeS003G033082P07AtanH0 = N3.frac (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanH0_exact : hsum (-q11EdgeS003G033082P07AtanDown ^ 2) 0 6 = q11EdgeS003G033082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge8 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (-10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P07AtanH0 = N3.frac (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_203b1e29ce88880d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P07AtanH1 = N3.frac (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5a74da42c35f115
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10349562301018347699601 : Int) * (2454469741647110860533634132080931960911526784116501239440472504330146059647603418763331558746555387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25402687507141182081246053824930283829208204497882831387306123707370736879583483379462560397013966661257510369334184300587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH1) = N3.frac (-25402687507141182081246053824930283829208204497882831387306123707370736879583483379462560397013966661257510369334184300587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25402687507141182081246053824930283829208204497882831387306123707370736879583483379462560397013966661257510369334184300587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH1)) = N3.frac (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P07AtanDown ^ 2)) * q11EdgeS003G033082P07AtanH1)) = q11EdgeS003G033082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P07AtanDown ^ 2) 0 5 q11EdgeS003G033082P07AtanH1 q11EdgeS003G033082P07AtanH0 q11EdgeS003G033082P07AtanH1_exact hBridge33
theorem q11EdgeS003G033082P07AtanP0_exact : (q11EdgeS003G033082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4af489859f162c87 : q11EdgeS003G033082P07AtanP1 = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanP1_exact : (q11EdgeS003G033082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P07AtanP1 = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4af489859f162c87
  have hBridge2 : q11EdgeS003G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge10 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10349562301018347699601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07AtanP0 * (q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10349562301018347699601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10349562301018347699601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P07AtanP0 * (q11EdgeS003G033082P07AtanDown ^ 2)) = q11EdgeS003G033082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07AtanDown ^ 2) 0 q11EdgeS003G033082P07AtanP0 q11EdgeS003G033082P07AtanP1 q11EdgeS003G033082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8833e168c4ce7ad6 : q11EdgeS003G033082P07AtanP2 = N3.frac (107113439822660195921201501321882648535559201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanP2_exact : (q11EdgeS003G033082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P07AtanP2 = N3.frac (107113439822660195921201501321882648535559201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8833e168c4ce7ad6
  have hBridge2 : q11EdgeS003G033082P07AtanP1 = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4af489859f162c87
  have hBridge3 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge10 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10349562301018347699601 : Int) * (10349562301018347699601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (107113439822660195921201501321882648535559201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07AtanP1 * (q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (107113439822660195921201501321882648535559201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107113439822660195921201501321882648535559201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (107113439822660195921201501321882648535559201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P07AtanP1 * (q11EdgeS003G033082P07AtanDown ^ 2)) = q11EdgeS003G033082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07AtanDown ^ 2) 1 q11EdgeS003G033082P07AtanP1 q11EdgeS003G033082P07AtanP2 q11EdgeS003G033082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c05a3158d9d6f29 : q11EdgeS003G033082P07AtanP3 = N3.frac (1108577218721001374456436984693020336242900471866386203786499578801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanP3_exact : (q11EdgeS003G033082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P07AtanP3 = N3.frac (1108577218721001374456436984693020336242900471866386203786499578801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c05a3158d9d6f29
  have hBridge2 : q11EdgeS003G033082P07AtanP2 = N3.frac (107113439822660195921201501321882648535559201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8833e168c4ce7ad6
  have hBridge3 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge10 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107113439822660195921201501321882648535559201 : Int) * (10349562301018347699601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1108577218721001374456436984693020336242900471866386203786499578801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07AtanP2 * (q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (1108577218721001374456436984693020336242900471866386203786499578801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1108577218721001374456436984693020336242900471866386203786499578801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1108577218721001374456436984693020336242900471866386203786499578801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P07AtanP2 * (q11EdgeS003G033082P07AtanDown ^ 2)) = q11EdgeS003G033082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07AtanDown ^ 2) 2 q11EdgeS003G033082P07AtanP2 q11EdgeS003G033082P07AtanP3 q11EdgeS003G033082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6940d1203d83462e : q11EdgeS003G033082P07AtanP4 = N3.frac (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanP4_exact : (q11EdgeS003G033082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P07AtanP4 = N3.frac (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6940d1203d83462e
  have hBridge2 : q11EdgeS003G033082P07AtanP3 = N3.frac (1108577218721001374456436984693020336242900471866386203786499578801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c05a3158d9d6f29
  have hBridge3 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge10 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1108577218721001374456436984693020336242900471866386203786499578801 : Int) * (10349562301018347699601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07AtanP3 * (q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P07AtanP3 * (q11EdgeS003G033082P07AtanDown ^ 2)) = q11EdgeS003G033082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07AtanDown ^ 2) 3 q11EdgeS003G033082P07AtanP3 q11EdgeS003G033082P07AtanP4 q11EdgeS003G033082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c0d49deef551ef16 : q11EdgeS003G033082P07AtanP5 = N3.frac (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanP5_exact : (q11EdgeS003G033082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P07AtanP5 = N3.frac (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0d49deef551ef16
  have hBridge2 : q11EdgeS003G033082P07AtanP4 = N3.frac (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6940d1203d83462e
  have hBridge3 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge10 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11473288990642647103837129590209432150261800474854230514642005099387733844112153775758401 : Int) * (10349562301018347699601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07AtanP4 * (q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P07AtanP4 * (q11EdgeS003G033082P07AtanDown ^ 2)) = q11EdgeS003G033082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07AtanDown ^ 2) 4 q11EdgeS003G033082P07AtanP4 q11EdgeS003G033082P07AtanP5 q11EdgeS003G033082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a56e91f81a1e5ee : q11EdgeS003G033082P07AtanP6 = N3.frac (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanP6_exact : (q11EdgeS003G033082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P07AtanP6 = N3.frac (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a56e91f81a1e5ee
  have hBridge2 : q11EdgeS003G033082P07AtanP5 = N3.frac (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0d49deef551ef16
  have hBridge3 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101732798551 : Int) * (-101732798551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10349562301018347699601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P07AtanDown ^ 2) = (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanDown) := pow_two q11EdgeS003G033082P07AtanDown
  have hBridge10 : (q11EdgeS003G033082P07AtanDown ^ 2) = N3.frac (10349562301018347699601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118743519206243990688555360639883773985118168366705037613320749063419707516464833823099865433671434057500098001 : Int) * (10349562301018347699601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P07AtanP5 * (q11EdgeS003G033082P07AtanDown ^ 2)) = N3.frac (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P07AtanP5 * (q11EdgeS003G033082P07AtanDown ^ 2)) = q11EdgeS003G033082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P07AtanDown ^ 2) 5 q11EdgeS003G033082P07AtanP5 q11EdgeS003G033082P07AtanP6 q11EdgeS003G033082P07AtanP5_exact hBridge19
def q11EdgeS003G033082P07AtanSeries : QI := ⟨((-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279 : Rat) / (45045 * 2 ^ 520)), ((-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G033082P07AtanShifted : QI := ⟨((5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G033082P07AtanPositive : QI := ⟨((3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G033082P07AtanValue : QI := ⟨((1318766859535 : Rat) / 1099511627776), ((1318766859537 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7a6ddda947415266 : q11EdgeS003G033082P07AtanSeries.lo = N3.frac (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7515e5e40e625b0e : q11EdgeS003G033082P07AtanSeries.hi = N3.frac (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanSeries_exact : atser q11EdgeS003G033082P07AtanRatio = q11EdgeS003G033082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P07AtanRatio q11EdgeS003G033082P07AtanDown q11EdgeS003G033082P07AtanUp q11EdgeS003G033082P07AtanH0 q11EdgeS003G033082P07AtanP6 q11EdgeS003G033082P07AtanSeries
    q11EdgeS003G033082P07AtanDown_exact q11EdgeS003G033082P07AtanUp_exact q11EdgeS003G033082P07AtanH0_exact q11EdgeS003G033082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P07AtanDown = N3.frac (-101732798551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P07AtanUp = N3.frac (-50866399275) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P07AtanH0 = N3.frac (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_203b1e29ce88880d
  have hBridge7 : q11EdgeS003G033082P07AtanP6 = N3.frac (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a56e91f81a1e5ee
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-101732798551 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101732798550 rfl
  have hBridge11 : q11EdgeS003G033082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-101732798551 : Int) * (8922093140063997081076513877165505860723222367655376640570928546705973273408771256012258588718663619264146980516235880247253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-907669504071389642297009000483034366614965444296261689967233407469053973652084571264334350592635367192532027625713146789991949520130403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanH0) = N3.frac (-907669504071389642297009000483034366614965444296261689967233407469053973652084571264334350592635367192532027625713146789991949520130403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G033082P07AtanDown) = N3.frac (101732798551) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-101732798551) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (101732798551 : Int) * (1228943449867190920258029331334665399163662336982854327667291084768152278152726707819079448782965510647711007637576952660150408597601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (125023856415909901594866402904918747016106864407662596457555069678596700253803064577915846117301552415104429469258838542735545083220080954876151 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G033082P07AtanDown) * q11EdgeS003G033082P07AtanP6) = N3.frac (125023856415909901594866402904918747016106864407662596457555069678596700253803064577915846117301552415104429469258838542735545083220080954876151) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (125023856415909901594866402904918747016106864407662596457555069678596700253803064577915846117301552415104429469258838542735545083220080954876151 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (125023856415909901594866402904918747016106864407662596457555069678596700253803064577915846117301552415104429469258838542735545083220080954876151 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G033082P07AtanDown) * q11EdgeS003G033082P07AtanP6) / (13 : Rat)) = N3.frac (125023856415909901594866402904918747016106864407662596457555069678596700253803064577915846117301552415104429469258838542735545083220080954876151) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-907669504071389642297009000483034366614965444296261689967233407469053973652084571264334350592635367192532027625713146789991949520130403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (125023856415909901594866402904918747016106864407662596457555069678596700253803064577915846117301552415104429469258838542735545083220080954876151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanH0) - (((-q11EdgeS003G033082P07AtanDown) * q11EdgeS003G033082P07AtanP6) / (13 : Rat))) = N3.frac (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-907669504071389642297009000483034366614965444296261689967233407469053973652084571264334350592635367192532027625713146789991949520130403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (125023856415909901594866402904918747016106864407662596457555069678596700253803064577915846117301552415104429469258838542735545083220080954876151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14264966288932780100017600828857870949151211444761427369365904170845104340105467771103458196078684140966597196078666170118925865896001816093860795282052837232849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanH0) + (((-q11EdgeS003G033082P07AtanDown) * q11EdgeS003G033082P07AtanP6) / (13 : Rat))) = N3.frac (-14264966288932780100017600828857870949151211444761427369365904170845104340105467771103458196078684140966597196078666170118925865896001816093860795282052837232849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-50866399275 : Int) * 1099511627776 - (-101732798551 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G033082P07AtanUp - q11EdgeS003G033082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14264966288932780100017600828857870949151211444761427369365904170845104340105467771103458196078684140966597196078666170118925865896001816093860795282052837232849 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanH0) + (((-q11EdgeS003G033082P07AtanDown) * q11EdgeS003G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P07AtanUp - q11EdgeS003G033082P07AtanDown)) = N3.frac (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G033082P07AtanSeries.lo = N3.frac (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a6ddda947415266
  have hBridge53 : q11EdgeS003G033082P07AtanSeries.hi = N3.frac (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7515e5e40e625b0e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanH0) - (((-q11EdgeS003G033082P07AtanDown) * q11EdgeS003G033082P07AtanP6) / (13 : Rat))) = q11EdgeS003G033082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G033082P07AtanDown * q11EdgeS003G033082P07AtanH0) + (((-q11EdgeS003G033082P07AtanDown) * q11EdgeS003G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P07AtanUp - q11EdgeS003G033082P07AtanDown)) = q11EdgeS003G033082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0c722670e89f101e : q11EdgeS003G033082P07AtanShifted.lo = N3.frac (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07dd4f74806bbb14 : q11EdgeS003G033082P07AtanShifted.hi = N3.frac (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanShifted_exact : atanS q11EdgeS003G033082P07AtanReduced = q11EdgeS003G033082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P07AtanReduced q11EdgeS003G033082P07AtanRatio q11EdgeS003G033082P07AtanIndex q11EdgeS003G033082P07AtanSeries q11EdgeS003G033082P07AtanShifted
    q11EdgeS003G033082P07AtanIndex_exact q11EdgeS003G033082P07AtanRatio_exact q11EdgeS003G033082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P07AtanSeries.lo = N3.frac (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a6ddda947415266
  have hBridge9 : q11EdgeS003G033082P07AtanSeries.hi = N3.frac (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7515e5e40e625b0e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14264966288933646515342563084475923373323342531678248989936249272638555196738340446236217051316209097780190095836902843815147829647102973421287510443070128959279 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G033082P07AtanSeries.lo) = N3.frac (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14264966288792160936568616958795286901935178268518981766029560545354653614859142901128321853720364952554102200237771766006562104567676362029387254470430996254929 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G033082P07AtanSeries.hi) = N3.frac (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P07AtanShifted.lo = N3.frac (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c722670e89f101e
  have hBridge21 : q11EdgeS003G033082P07AtanShifted.hi = N3.frac (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07dd4f74806bbb14
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G033082P07AtanSeries.lo) = q11EdgeS003G033082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G033082P07AtanSeries.hi) = q11EdgeS003G033082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_09d72f217930f2da : q11EdgeS003G033082P07AtanPositive.lo = N3.frac (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62cdeddcf1397f06 : q11EdgeS003G033082P07AtanPositive.hi = N3.frac (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P07AtanPositive_exact : atanP q11EdgeS003G033082P07AtanMagnitude = q11EdgeS003G033082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P07AtanMagnitude q11EdgeS003G033082P07AtanReduced q11EdgeS003G033082P07AtanShifted q11EdgeS003G033082P07AtanPositive
    q11EdgeS003G033082P07AtanReduced_exact q11EdgeS003G033082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P07AtanMagnitude = N3.frac (191557050918962087867) (74603274353125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74603274353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74603274353124999999 rfl
  have hInt7 : (1 : Int) * 74603274353125000000 < (191557050918962087867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116953776565837087866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P07AtanShifted.lo = N3.frac (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c722670e89f101e
  have hBridge24 : q11EdgeS003G033082P07AtanShifted.hi = N3.frac (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07dd4f74806bbb14
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1095213046084435053688239090830451855115946347560743452603673205049909407262641272144680369720925326942821342532106090437653144550629096543427079687019750512290688694925876531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P07AtanShifted.hi) = N3.frac (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5476065230408682152164591895518366441040905355747807352564317908200198283532074201646005303772023384815194450210700522071320276619270471366785844759698709949890838708528819713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P07AtanShifted.lo) = N3.frac (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P07AtanPositive.lo = N3.frac (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d72f217930f2da
  have hBridge46 : q11EdgeS003G033082P07AtanPositive.hi = N3.frac (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62cdeddcf1397f06
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P07AtanShifted.hi) = q11EdgeS003G033082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P07AtanShifted.lo) = q11EdgeS003G033082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P07AtanValue_exact : atanI q11EdgeS003G033082P07AtanArgument = q11EdgeS003G033082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P07AtanArgument q11EdgeS003G033082P07AtanMagnitude q11EdgeS003G033082P07AtanPositive q11EdgeS003G033082P07AtanValue
    q11EdgeS003G033082P07AtanMagnitude_exact q11EdgeS003G033082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P07AtanArgument = N3.frac (191557050918962087867) (74603274353125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74603274353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74603274353124999999 rfl
  have hInt7 : (0 : Int) * 74603274353125000000 ≤ (191557050918962087867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191557050918962087867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P07AtanPositive.lo = N3.frac (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d72f217930f2da
  have hBridge10 : q11EdgeS003G033082P07AtanPositive.hi = N3.frac (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62cdeddcf1397f06
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1318766859535 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314451926847335063429940900963947141323671797488494566199444461467839527880091505852587851245314738714154922867935229233747683144316036860947507728925274554081172486331826176 rfl
  have hInt13 : (3537061549607664332306354634742627836269940215225641858973883260284614023574299058377040819819052143354514022667464528444392698541317322537993674708703238316406295251503325901 : Int) * 1099511627776 < ((1318766859535 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2634545671806299147264941696908036934908301021791702502646052732049967409300879800641750174931092316463078890862583638738456143277872113740796162776343563845918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P07AtanPositive.lo) = N3.frac (1318766859535) 1099511627776 := root129_rdn_cert (1318766859535 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1318766859537 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1663109963089152031940373288267727763890899108296534589890895526057604148185339902463878304693742637923939007061370293749938516293919557318099857733799252605000089241839992831 rfl
  have hInt17 : (17685307748051814777882101672313372871155899523130918807229263738954423797373764880800545817357388249333840826441562748718339784183724595739623022879470937958637672786248913407 : Int) * 1099511627776 ≤ (1318766859537 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13081878030179019021534039701092192617268964988104450754336590441531430537719516630007811826188292637962230061591224046111080615817021195690618494792544939394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS003G033082P07AtanPositive.hi) = N3.frac (1318766859537) 1099511627776 := root129_rup_cert (1318766859537 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P07AtanValue.lo = N3.frac (1318766859535) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G033082P07AtanValue.hi = N3.frac (1318766859537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1318766859535 : Int) * 1099511627776 = (1318766859535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P07AtanPositive.lo) = q11EdgeS003G033082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1318766859537 : Int) * 1099511627776 = (1318766859537 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P07AtanPositive.hi) = q11EdgeS003G033082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P07 : EV := ⟨⟨((-194478687905 : Rat) / 549755813888), ((-388957375805 : Rat) / 1099511627776)⟩, ⟨((509700117229 : Rat) / 2199023255552), ((254850058617 : Rat) / 1099511627776)⟩, ⟨((1318766859535 : Rat) / 1099511627776), ((1318766859537 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G033082P07AtU_exact : edge q11EdgeS003G033082P07U q11EdgeS003G033082Y = q11EdgeS003G033082P07 := by
  refine q11Edge082_exact q11EdgeS003G033082P07U q11EdgeS003G033082Y q11EdgeS003G033082P07LogArgument q11EdgeS003G033082P07AtanArgument q11EdgeS003G033082P07LogValue q11EdgeS003G033082P07AtanValue q11EdgeS003G033082P07
    q11EdgeS003G033082P07LogArgument_exact q11EdgeS003G033082P07AtanArgument_exact q11EdgeS003G033082P07LogValue_exact q11EdgeS003G033082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P07U = N3.frac (191557050918962087867) (163042423997049805625) := rfl
  have hBridge5 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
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
  have hInt17 : 0 < (163042423997049805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163042423997049805624 rfl
  have hInt18 : (0 : Int) * 163042423997049805625 ≤ (191557050918962087867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191557050918962087867 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P07LogValue.lo = N3.frac (509700117229) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G033082P07LogValue.hi = N3.frac (254850058617) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (509700117229 : Int) * (2199023255552 : Int) = (509700117229 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.lo) = N3.frac (509700117229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (254850058617 : Int) * (1099511627776 : Int) = (254850058617 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.hi) = N3.frac (254850058617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P07AtanValue.lo = N3.frac (1318766859535) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G033082P07AtanValue.hi = N3.frac (1318766859537) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((509700117229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1689323138323 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1689323138323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (358534082011081992008976302080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191557050918962087867 : Int) * (-1689323138323 : Int) * (358534082011081992008976302080000 : Int) = (-323601758426319745425336921027041 : Int) * 163042423997049805625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.lo) - (1 : Rat))) = N3.frac (-323601758426319745425336921027041) (358534082011081992008976302080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (1318766859535 : Int) * (4481676025138524900112203776 : Int) = (2459608145742466621582421875 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.lo) = N3.frac (2459608145742466621582421875) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (358534082011081992008976302080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (358534082011081992008976302080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-323601758426319745425336921027041 : Int) * 4481676025138524900112203776 + (2459608145742466621582421875 : Int) * 358534082011081992008976302080000) * (358534082011081992008976302080000 : Int) = (-126833106766922415698743171027041 : Int) * 358534082011081992008976302080000 * 4481676025138524900112203776 := rfl
  have hBridge57 : ((q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.lo)) = N3.frac (-126833106766922415698743171027041) (358534082011081992008976302080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((254850058617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-844661569159 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.hi) - (1 : Rat)) = N3.frac (-844661569159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (163042423997049805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (179267041005540996004488151040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (191557050918962087867 : Int) * (-844661569159 : Int) * (179267041005540996004488151040000 : Int) = (-161800879212680980085371055293853 : Int) * 163042423997049805625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.hi) - (1 : Rat))) = N3.frac (-161800879212680980085371055293853) (179267041005540996004488151040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (1318766859537 : Int) * (4481676025138524900112203776 : Int) = (2459608145746196785300078125 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.hi) = N3.frac (2459608145746196785300078125) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (179267041005540996004488151040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (179267041005540996004488151040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-161800879212680980085371055293853 : Int) * 4481676025138524900112203776 + (2459608145746196785300078125 : Int) * 179267041005540996004488151040000) * (179267041005540996004488151040000 : Int) = (-63416553382833108673367930293853 : Int) * 179267041005540996004488151040000 * 4481676025138524900112203776 := rfl
  have hBridge77 : ((q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.hi)) = N3.frac (-63416553382833108673367930293853) (179267041005540996004488151040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (358534082011081992008976302080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-388957375810 : Int) * 358534082011081992008976302080000 ≤ (-126833106766922415698743171027041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291713031731572008208833062109184 rfl
  have hInt80 : (-126833106766922415698743171027041 : Int) * 1099511627776 < ((-388957375810 : Int)+1) * 358534082011081992008976302080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66821050279509983800143239970815 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.lo))) = N3.frac (-388957375810) 1099511627776 := root129_rdn_cert (-388957375810 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (179267041005540996004488151040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-388957375805 : Int)-1) * 179267041005540996004488151040000 < (-63416553382833108673367930293853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119390699256165289188955701379071 rfl
  have hInt84 : (-63416553382833108673367930293853 : Int) * 1099511627776 ≤ (-388957375805 : Int) * 179267041005540996004488151040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59876341749375706815532449660928 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.hi))) = N3.frac (-388957375805) 1099511627776 := root129_rup_cert (-388957375805 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P07.g.lo = N3.frac (-194478687905) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-388957375810 : Int) * 549755813888 = (-194478687905 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.lo))) = q11EdgeS003G033082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P07.g.hi = N3.frac (-388957375805) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-388957375805 : Int) * 1099511627776 = (-388957375805 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P07AtanValue.hi))) = q11EdgeS003G033082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P07.l.lo = N3.frac (509700117229) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (509700117229 : Int) * 2199023255552 = (509700117229 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.lo) = q11EdgeS003G033082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P07.l.hi = N3.frac (254850058617) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (254850058617 : Int) * 1099511627776 = (254850058617 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P07LogValue.hi) = q11EdgeS003G033082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P07.a.lo = N3.frac (1318766859535) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1318766859535 : Int) * 1099511627776 = (1318766859535 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G033082P07AtanValue.lo = q11EdgeS003G033082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P07.a.hi = N3.frac (1318766859537) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1318766859537 : Int) * 1099511627776 = (1318766859537 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G033082P07AtanValue.hi = q11EdgeS003G033082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P07_exact : edge (q11EdgeS003G033082X - pinnedEdge 7) q11EdgeS003G033082Y = q11EdgeS003G033082P07 := by
  rw [q11EdgeS003G033082P07U_exact]
  exact q11EdgeS003G033082P07AtU_exact

end Li2Lean.P0.Q11Data
end
