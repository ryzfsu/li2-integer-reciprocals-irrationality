/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082P07U : Rat := ((795633667241504079547 : Rat) / 629110204484391405625)
def q11EdgeS002G025082P07LogArgument : Rat := ((646504384533537548267991900635843703725209 : Rat) / 395779649386392768251816028843363281640625)
def q11EdgeS002G025082P07AtanArgument : Rat := ((795633667241504079547 : Rat) / 116066584706250000000)
theorem q11EdgeS002G025082P07U_exact : q11EdgeS002G025082X - pinnedEdge 7 = q11EdgeS002G025082P07U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (36 : Int) * 5032881635875131245000) * (629110204484391405625 : Int) = (795633667241504079547 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 7) = N3.frac (795633667241504079547) (629110204484391405625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P07U = N3.frac (795633667241504079547) (629110204484391405625) := rfl
  have hInt9 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (795633667241504079547 : Int) * 629110204484391405625 = (795633667241504079547 : Int) * 629110204484391405625 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 7) = q11EdgeS002G025082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P07LogArgument_exact : q11EdgeS002G025082P07U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P07LogArgument := by
  have hBridge1 : q11EdgeS002G025082P07U = N3.frac (795633667241504079547) (629110204484391405625) := rfl
  have hInt2 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (795633667241504079547 : Int) * (795633667241504079547 : Int) * (395779649386392768251816028843363281640625 : Int) = (633032932448164441869202838135843703725209 : Int) * 629110204484391405625 * 629110204484391405625 := rfl
  have hBridge6 : (q11EdgeS002G025082P07U * q11EdgeS002G025082P07U) = N3.frac (633032932448164441869202838135843703725209) (395779649386392768251816028843363281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07U ^ 2) = (q11EdgeS002G025082P07U * q11EdgeS002G025082P07U) := pow_two q11EdgeS002G025082P07U
  have hBridge8 : (q11EdgeS002G025082P07U ^ 2) = N3.frac (633032932448164441869202838135843703725209) (395779649386392768251816028843363281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((633032932448164441869202838135843703725209 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 395779649386392768251816028843363281640625) * (395779649386392768251816028843363281640625 : Int) = (646504384533537548267991900635843703725209 : Int) * 395779649386392768251816028843363281640625 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P07U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (646504384533537548267991900635843703725209) (395779649386392768251816028843363281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P07LogArgument = N3.frac (646504384533537548267991900635843703725209) (395779649386392768251816028843363281640625) := rfl
  have hInt23 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646504384533537548267991900635843703725209 : Int) * 395779649386392768251816028843363281640625 = (646504384533537548267991900635843703725209 : Int) * 395779649386392768251816028843363281640625 := rfl
  have hBridge26 : ((q11EdgeS002G025082P07U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P07AtanArgument_exact : q11EdgeS002G025082P07U / q11EdgeS002G025082Y = q11EdgeS002G025082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P07U = N3.frac (795633667241504079547) (629110204484391405625) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116066584706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (795633667241504079547 : Int) * 4395529812991381 * (116066584706250000000 : Int) = (795633667241504079547 : Int) * 629110204484391405625 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P07U / q11EdgeS002G025082Y) = N3.frac (795633667241504079547) (116066584706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P07AtanArgument = N3.frac (795633667241504079547) (116066584706250000000) := rfl
  have hInt10 : (116066584706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116066584706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795633667241504079547 : Int) * 116066584706250000000 = (795633667241504079547 : Int) * 116066584706250000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P07U / q11EdgeS002G025082Y) = q11EdgeS002G025082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P07LogK : Int := 1
def q11EdgeS002G025082P07LogDown : Rat := ((898023798475 : Rat) / 1099511627776)
def q11EdgeS002G025082P07LogUp : Rat := ((224505949619 : Rat) / 274877906944)
def q11EdgeS002G025082P07LogY : Rat := ((-201487829301 : Rat) / 1997535426251)
theorem q11EdgeS002G025082P07LogK_exact : logRed q11EdgeS002G025082P07LogArgument = q11EdgeS002G025082P07LogK := by
  have hBridge1 : q11EdgeS002G025082P07LogArgument = N3.frac (646504384533537548267991900635843703725209) (395779649386392768251816028843363281640625) := rfl
  have hInt2 : (395779649386392768251816028843363281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (136532699566173816466138555614999411247189 : Int) * 646504384533537548267991900635843703725209 + (-223025587694015358572006601417339937977996 : Int) * 395779649386392768251816028843363281640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P07LogArgument.num = (646504384533537548267991900635843703725209 : Int) ∧ q11EdgeS002G025082P07LogArgument.den = (395779649386392768251816028843363281640625 : Nat) := N3.canonical hInt2 (136532699566173816466138555614999411247189) (-223025587694015358572006601417339937977996) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 646504384533537548267991900635843703725209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (646504384533537548267991900635843703725209 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 646504384533537548267991900635843703725209 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395779649386392768251816028843363281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395779649386392768251816028843363281640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395779649386392768251816028843363281640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646504384533537548267991900635843703725209 : Int) * 1 * (395779649386392768251816028843363281640625 : Int) = (646504384533537548267991900635843703725209 : Int) * 395779649386392768251816028843363281640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P07LogArgument / pow2z (0 : Int)) = N3.frac (646504384533537548267991900635843703725209) (395779649386392768251816028843363281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (395779649386392768251816028843363281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395779649386392768251816028843363281640624 rfl
  have hInt41 : (4 : Int) * 395779649386392768251816028843363281640625 < (646504384533537548267991900635843703725209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356394556055041571796711586534077984613126 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G025082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 646504384533537548267991900635843703725209 : Int) - (Nat.log2 395779649386392768251816028843363281640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G025082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G025082P07LogDown_exact : rdn (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK) = q11EdgeS002G025082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogArgument = N3.frac (646504384533537548267991900635843703725209) (395779649386392768251816028843363281640625) := rfl
  have hInt10 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791559298772785536503632057686726563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646504384533537548267991900635843703725209 : Int) * 1 * (791559298772785536503632057686726563281250 : Int) = (646504384533537548267991900635843703725209 : Int) * 395779649386392768251816028843363281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK) = N3.frac (646504384533537548267991900635843703725209) (791559298772785536503632057686726563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791559298772785536503632057686726563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898023798475 : Int) * 791559298772785536503632057686726563281250 ≤ (646504384533537548267991900635843703725209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646634712223513069286050147514637849711434 rfl
  have hInt18 : (646504384533537548267991900635843703725209 : Int) * 1099511627776 < ((898023798475 : Int)+1) * 791559298772785536503632057686726563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144924586549272467217581910172088713569815 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK)) = N3.frac (898023798475) 1099511627776 := root129_rdn_cert (898023798475 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P07LogDown = N3.frac (898023798475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898023798475 : Int) * 1099511627776 = (898023798475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK)) = q11EdgeS002G025082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P07LogUp_exact : rup (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK) = q11EdgeS002G025082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogArgument = N3.frac (646504384533537548267991900635843703725209) (395779649386392768251816028843363281640625) := rfl
  have hInt10 : (395779649386392768251816028843363281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791559298772785536503632057686726563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646504384533537548267991900635843703725209 : Int) * 1 * (791559298772785536503632057686726563281250 : Int) = (646504384533537548267991900635843703725209 : Int) * 395779649386392768251816028843363281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK) = N3.frac (646504384533537548267991900635843703725209) (791559298772785536503632057686726563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791559298772785536503632057686726563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898023798476 : Int)-1) * 791559298772785536503632057686726563281250 < (646504384533537548267991900635843703725209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646634712223513069286050147514637849711433 rfl
  have hInt18 : (646504384533537548267991900635843703725209 : Int) * 1099511627776 ≤ (898023798476 : Int) * 791559298772785536503632057686726563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144924586549272467217581910172088713569816 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK)) = N3.frac (898023798476) 1099511627776 := root129_rup_cert (898023798476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P07LogUp = N3.frac (224505949619) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898023798476 : Int) * 274877906944 = (224505949619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P07LogArgument / pow2z q11EdgeS002G025082P07LogK)) = q11EdgeS002G025082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P07LogY_exact : logCoordinate q11EdgeS002G025082P07LogDown = q11EdgeS002G025082P07LogY := by
  have hBridge1 : q11EdgeS002G025082P07LogDown = N3.frac (898023798475) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((898023798475 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-201487829301 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P07LogDown - (1 : Rat)) = N3.frac (-201487829301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((898023798475 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1997535426251 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P07LogDown + (1 : Rat)) = N3.frac (1997535426251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-201487829301 : Int) * 1099511627776 * (1997535426251 : Int) = (-201487829301 : Int) * 1099511627776 * (1997535426251 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P07LogDown - (1 : Rat)) / (q11EdgeS002G025082P07LogDown + (1 : Rat))) = N3.frac (-201487829301) (1997535426251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P07LogDown = ((q11EdgeS002G025082P07LogDown - (1 : Rat)) / (q11EdgeS002G025082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P07LogDown = N3.frac (-201487829301) (1997535426251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt23 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-201487829301 : Int) * 1997535426251 = (-201487829301 : Int) * 1997535426251 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P07LogDown = q11EdgeS002G025082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P07LogH0 : Rat := ((35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092 : Rat) / 35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035)
def q11EdgeS002G025082P07LogH1 : Rat := ((8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571 : Rat) / 26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105)
def q11EdgeS002G025082P07LogH2 : Rat := ((447955396580967414222957334257421847798863979127163695064040333733719713312 : Rat) / 2223489003291075582916494697751425490079425186604751484919435380630916075035)
def q11EdgeS002G025082P07LogH3 : Rat := ((16048319879794461910431136741101611000115023235061 : Rat) / 111448955094947605778210145507840301519350213810007)
def q11EdgeS002G025082P07LogH4 : Rat := ((4023363788964842462400220 : Rat) / 35911330012149878339235009)
def q11EdgeS002G025082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P07LogP1 : Rat := ((40597345356428914148601 : Rat) / 3990147779127764259915001)
def q11EdgeS002G025082P07LogP2 : Rat := ((1648144449989160318373842969840782120710257201 : Rat) / 15921279299278229396887163643977185931335744830001)
def q11EdgeS002G025082P07LogP3 : Rat := ((66910289433491524375012379485173135041862119984415291732774644325801 : Rat) / 63528257236887873797614134221469299716555005331564328140555296589454745001)
def q11EdgeS002G025082P07LogP4 : Rat := ((2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401 : Rat) / 253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001)
def q11EdgeS002G025082P07LogP5 : Rat := ((110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001 : Rat) / 1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001)
def q11EdgeS002G025082P07LogP6 : Rat := ((4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601 : Rat) / 4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001)
theorem q11EdgeS002G025082P07LogH6_exact : hsum (q11EdgeS002G025082P07LogY ^ 2) 6 0 = q11EdgeS002G025082P07LogH6 := by
  have hBridge1 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt2 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge6 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge8 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P07LogH5_exact : hsum (q11EdgeS002G025082P07LogY ^ 2) 5 1 = q11EdgeS002G025082P07LogH5 := by
  have hBridge1 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt2 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge6 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge8 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40597345356428914148601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3990147779127764259915001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH6)) = q11EdgeS002G025082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 5 0 q11EdgeS002G025082P07LogH6 q11EdgeS002G025082P07LogH5 q11EdgeS002G025082P07LogH6_exact hBridge32
theorem q11EdgeS002G025082P07LogH4_exact : hsum (q11EdgeS002G025082P07LogY ^ 2) 4 2 = q11EdgeS002G025082P07LogH4 := by
  have hBridge1 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt2 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge6 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge8 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogH4 = N3.frac (4023363788964842462400220) (35911330012149878339235009) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40597345356428914148601 : Int) * (1 : Int) * (3990147779127764259915001 : Int) = (3690667759675355831691 : Int) * 3990147779127764259915001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH5) = N3.frac (3690667759675355831691) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35911330012149878339235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3990147779127764259915001 + (3690667759675355831691 : Int) * 9) * (35911330012149878339235009 : Int) = (4023363788964842462400220 : Int) * 9 * 3990147779127764259915001 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH5)) = N3.frac (4023363788964842462400220) (35911330012149878339235009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35911330012149878339235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35911330012149878339235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4023363788964842462400220 : Int) * 35911330012149878339235009 = (4023363788964842462400220 : Int) * 35911330012149878339235009 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH5)) = q11EdgeS002G025082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 4 1 q11EdgeS002G025082P07LogH5 q11EdgeS002G025082P07LogH4 q11EdgeS002G025082P07LogH5_exact hBridge32
theorem q11EdgeS002G025082P07LogH3_exact : hsum (q11EdgeS002G025082P07LogY ^ 2) 3 3 = q11EdgeS002G025082P07LogH3 := by
  have hBridge1 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt2 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge6 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge8 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogH3 = N3.frac (16048319879794461910431136741101611000115023235061) (111448955094947605778210145507840301519350213810007) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P07LogH4 = N3.frac (4023363788964842462400220) (35911330012149878339235009) := rfl
  have hInt19 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35911330012149878339235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15921279299278229396887163643977185931335744830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40597345356428914148601 : Int) * (4023363788964842462400220 : Int) * (15921279299278229396887163643977185931335744830001 : Int) = (18148654359461787649139013874917866968468343580 : Int) * 3990147779127764259915001 * 35911330012149878339235009 := rfl
  have hBridge23 : ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH4) = N3.frac (18148654359461787649139013874917866968468343580) (15921279299278229396887163643977185931335744830001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15921279299278229396887163643977185931335744830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111448955094947605778210145507840301519350213810007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15921279299278229396887163643977185931335744830001 + (18148654359461787649139013874917866968468343580 : Int) * 7) * (111448955094947605778210145507840301519350213810007 : Int) = (16048319879794461910431136741101611000115023235061 : Int) * 7 * 15921279299278229396887163643977185931335744830001 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH4)) = N3.frac (16048319879794461910431136741101611000115023235061) (111448955094947605778210145507840301519350213810007) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111448955094947605778210145507840301519350213810007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111448955094947605778210145507840301519350213810007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16048319879794461910431136741101611000115023235061 : Int) * 111448955094947605778210145507840301519350213810007 = (16048319879794461910431136741101611000115023235061 : Int) * 111448955094947605778210145507840301519350213810007 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH4)) = q11EdgeS002G025082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 3 2 q11EdgeS002G025082P07LogH4 q11EdgeS002G025082P07LogH3 q11EdgeS002G025082P07LogH4_exact hBridge32
theorem q11EdgeS002G025082P07LogH2_exact : hsum (q11EdgeS002G025082P07LogY ^ 2) 2 4 = q11EdgeS002G025082P07LogH2 := by
  have hBridge1 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt2 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge6 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge8 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogH2 = N3.frac (447955396580967414222957334257421847798863979127163695064040333733719713312) (2223489003291075582916494697751425490079425186604751484919435380630916075035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P07LogH3 = N3.frac (16048319879794461910431136741101611000115023235061) (111448955094947605778210145507840301519350213810007) := rfl
  have hInt19 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111448955094947605778210145507840301519350213810007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444697800658215116583298939550285098015885037320950296983887076126183215007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40597345356428914148601 : Int) * (16048319879794461910431136741101611000115023235061 : Int) * (444697800658215116583298939550285098015885037320950296983887076126183215007 : Int) = (651519184550459527931678941427349956595788361242679616030651521507299661 : Int) * 3990147779127764259915001 * 111448955094947605778210145507840301519350213810007 := rfl
  have hBridge23 : ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH3) = N3.frac (651519184550459527931678941427349956595788361242679616030651521507299661) (444697800658215116583298939550285098015885037320950296983887076126183215007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444697800658215116583298939550285098015885037320950296983887076126183215007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2223489003291075582916494697751425490079425186604751484919435380630916075035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444697800658215116583298939550285098015885037320950296983887076126183215007 + (651519184550459527931678941427349956595788361242679616030651521507299661 : Int) * 5) * (2223489003291075582916494697751425490079425186604751484919435380630916075035 : Int) = (447955396580967414222957334257421847798863979127163695064040333733719713312 : Int) * 5 * 444697800658215116583298939550285098015885037320950296983887076126183215007 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH3)) = N3.frac (447955396580967414222957334257421847798863979127163695064040333733719713312) (2223489003291075582916494697751425490079425186604751484919435380630916075035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2223489003291075582916494697751425490079425186604751484919435380630916075035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2223489003291075582916494697751425490079425186604751484919435380630916075035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (447955396580967414222957334257421847798863979127163695064040333733719713312 : Int) * 2223489003291075582916494697751425490079425186604751484919435380630916075035 = (447955396580967414222957334257421847798863979127163695064040333733719713312 : Int) * 2223489003291075582916494697751425490079425186604751484919435380630916075035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH3)) = q11EdgeS002G025082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 2 3 q11EdgeS002G025082P07LogH3 q11EdgeS002G025082P07LogH2 q11EdgeS002G025082P07LogH3_exact hBridge32
theorem q11EdgeS002G025082P07LogH1_exact : hsum (q11EdgeS002G025082P07LogY ^ 2) 1 5 = q11EdgeS002G025082P07LogH1 := by
  have hBridge1 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt2 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge6 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge8 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogH1 = N3.frac (8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571) (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P07LogH2 = N3.frac (447955396580967414222957334257421847798863979127163695064040333733719713312) (2223489003291075582916494697751425490079425186604751484919435380630916075035) := rfl
  have hInt19 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2223489003291075582916494697751425490079425186604751484919435380630916075035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8872049708396891354630009155362783166704220350798571373358894002476884945093762834795704013638100035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40597345356428914148601 : Int) * (447955396580967414222957334257421847798863979127163695064040333733719713312 : Int) * (8872049708396891354630009155362783166704220350798571373358894002476884945093762834795704013638100035 : Int) = (18185799939273610139327454227334048804281520047507785918762252416681666189747096869351986285876512 : Int) * 3990147779127764259915001 * 2223489003291075582916494697751425490079425186604751484919435380630916075035 := rfl
  have hBridge23 : ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH2) = N3.frac (18185799939273610139327454227334048804281520047507785918762252416681666189747096869351986285876512) (8872049708396891354630009155362783166704220350798571373358894002476884945093762834795704013638100035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8872049708396891354630009155362783166704220350798571373358894002476884945093762834795704013638100035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8872049708396891354630009155362783166704220350798571373358894002476884945093762834795704013638100035 + (18185799939273610139327454227334048804281520047507785918762252416681666189747096869351986285876512 : Int) * 3) * (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 : Int) = (8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571 : Int) * 3 * 8872049708396891354630009155362783166704220350798571373358894002476884945093762834795704013638100035 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH2)) = N3.frac (8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571) (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571 : Int) * 26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 = (8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571 : Int) * 26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH2)) = q11EdgeS002G025082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 1 4 q11EdgeS002G025082P07LogH2 q11EdgeS002G025082P07LogH1 q11EdgeS002G025082P07LogH2_exact hBridge32
theorem q11EdgeS002G025082P07LogH0_exact : hsum (q11EdgeS002G025082P07LogY ^ 2) 0 6 = q11EdgeS002G025082P07LogH0 := by
  have hBridge1 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt2 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge6 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge8 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P07LogH0 = N3.frac (35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092) (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P07LogH1 = N3.frac (8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571) (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105) := rfl
  have hInt19 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40597345356428914148601 : Int) * (8926607108214712185047991518044785313117064910941094731115180759726929943663004125403759972495729571 : Int) * (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) = (120798850544448627754750079680724991625259109889102813621838434617753261985109698221835655618015899657678630434017934660057 : Int) * 3990147779127764259915001 * 26616149125190674063890027466088349500112661052395714120076682007430654835281288504387112040914300105 := rfl
  have hBridge23 : ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH1) = N3.frac (120798850544448627754750079680724991625259109889102813621838434617753261985109698221835655618015899657678630434017934660057) (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 + (120798850544448627754750079680724991625259109889102813621838434617753261985109698221835655618015899657678630434017934660057 : Int) * 1) * (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) = (35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092 : Int) * 1 * 35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH1)) = N3.frac (35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092) (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092 : Int) * 35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 = (35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092 : Int) * 35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P07LogY ^ 2) * q11EdgeS002G025082P07LogH1)) = q11EdgeS002G025082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 0 5 q11EdgeS002G025082P07LogH1 q11EdgeS002G025082P07LogH0 q11EdgeS002G025082P07LogH1_exact hBridge32
theorem q11EdgeS002G025082P07LogP0_exact : (q11EdgeS002G025082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P07LogP0 := by
  have hBridge1 : q11EdgeS002G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P07LogP1_exact : (q11EdgeS002G025082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P07LogP1 := by
  have hBridge1 : q11EdgeS002G025082P07LogP1 = N3.frac (40597345356428914148601) (3990147779127764259915001) := rfl
  have hBridge2 : q11EdgeS002G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt4 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge8 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge10 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40597345356428914148601 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1 * 3990147779127764259915001 := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogP0 * (q11EdgeS002G025082P07LogY ^ 2)) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40597345356428914148601 : Int) * 3990147779127764259915001 = (40597345356428914148601 : Int) * 3990147779127764259915001 := rfl
  have hBridge19 : (q11EdgeS002G025082P07LogP0 * (q11EdgeS002G025082P07LogY ^ 2)) = q11EdgeS002G025082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 0 q11EdgeS002G025082P07LogP0 q11EdgeS002G025082P07LogP1 q11EdgeS002G025082P07LogP0_exact hBridge19
theorem q11EdgeS002G025082P07LogP2_exact : (q11EdgeS002G025082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P07LogP2 := by
  have hBridge1 : q11EdgeS002G025082P07LogP2 = N3.frac (1648144449989160318373842969840782120710257201) (15921279299278229396887163643977185931335744830001) := rfl
  have hBridge2 : q11EdgeS002G025082P07LogP1 = N3.frac (40597345356428914148601) (3990147779127764259915001) := rfl
  have hBridge3 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt4 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge8 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge10 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge9.trans hBridge8
  have hInt11 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15921279299278229396887163643977185931335744830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40597345356428914148601 : Int) * (40597345356428914148601 : Int) * (15921279299278229396887163643977185931335744830001 : Int) = (1648144449989160318373842969840782120710257201 : Int) * 3990147779127764259915001 * 3990147779127764259915001 := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogP1 * (q11EdgeS002G025082P07LogY ^ 2)) = N3.frac (1648144449989160318373842969840782120710257201) (15921279299278229396887163643977185931335744830001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15921279299278229396887163643977185931335744830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15921279299278229396887163643977185931335744830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1648144449989160318373842969840782120710257201 : Int) * 15921279299278229396887163643977185931335744830001 = (1648144449989160318373842969840782120710257201 : Int) * 15921279299278229396887163643977185931335744830001 := rfl
  have hBridge19 : (q11EdgeS002G025082P07LogP1 * (q11EdgeS002G025082P07LogY ^ 2)) = q11EdgeS002G025082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 1 q11EdgeS002G025082P07LogP1 q11EdgeS002G025082P07LogP2 q11EdgeS002G025082P07LogP1_exact hBridge19
theorem q11EdgeS002G025082P07LogP3_exact : (q11EdgeS002G025082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P07LogP3 := by
  have hBridge1 : q11EdgeS002G025082P07LogP3 = N3.frac (66910289433491524375012379485173135041862119984415291732774644325801) (63528257236887873797614134221469299716555005331564328140555296589454745001) := rfl
  have hBridge2 : q11EdgeS002G025082P07LogP2 = N3.frac (1648144449989160318373842969840782120710257201) (15921279299278229396887163643977185931335744830001) := rfl
  have hBridge3 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt4 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge8 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge10 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge9.trans hBridge8
  have hInt11 : (15921279299278229396887163643977185931335744830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63528257236887873797614134221469299716555005331564328140555296589454745001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1648144449989160318373842969840782120710257201 : Int) * (40597345356428914148601 : Int) * (63528257236887873797614134221469299716555005331564328140555296589454745001 : Int) = (66910289433491524375012379485173135041862119984415291732774644325801 : Int) * 15921279299278229396887163643977185931335744830001 * 3990147779127764259915001 := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogP2 * (q11EdgeS002G025082P07LogY ^ 2)) = N3.frac (66910289433491524375012379485173135041862119984415291732774644325801) (63528257236887873797614134221469299716555005331564328140555296589454745001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63528257236887873797614134221469299716555005331564328140555296589454745001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63528257236887873797614134221469299716555005331564328140555296589454745001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66910289433491524375012379485173135041862119984415291732774644325801 : Int) * 63528257236887873797614134221469299716555005331564328140555296589454745001 = (66910289433491524375012379485173135041862119984415291732774644325801 : Int) * 63528257236887873797614134221469299716555005331564328140555296589454745001 := rfl
  have hBridge19 : (q11EdgeS002G025082P07LogP2 * (q11EdgeS002G025082P07LogY ^ 2)) = q11EdgeS002G025082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 2 q11EdgeS002G025082P07LogP2 q11EdgeS002G025082P07LogP3 q11EdgeS002G025082P07LogP2_exact hBridge19
theorem q11EdgeS002G025082P07LogP4_exact : (q11EdgeS002G025082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P07LogP4 := by
  have hBridge1 : q11EdgeS002G025082P07LogP4 = N3.frac (2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401) (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001) := rfl
  have hBridge2 : q11EdgeS002G025082P07LogP3 = N3.frac (66910289433491524375012379485173135041862119984415291732774644325801) (63528257236887873797614134221469299716555005331564328140555296589454745001) := rfl
  have hBridge3 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt4 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge8 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge10 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge9.trans hBridge8
  have hInt11 : (63528257236887873797614134221469299716555005331564328140555296589454745001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66910289433491524375012379485173135041862119984415291732774644325801 : Int) * (40597345356428914148601 : Int) * (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 : Int) = (2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401 : Int) * 63528257236887873797614134221469299716555005331564328140555296589454745001 * 3990147779127764259915001 := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogP3 * (q11EdgeS002G025082P07LogY ^ 2)) = N3.frac (2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401) (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401 : Int) * 253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 = (2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401 : Int) * 253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 := rfl
  have hBridge19 : (q11EdgeS002G025082P07LogP3 * (q11EdgeS002G025082P07LogY ^ 2)) = q11EdgeS002G025082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 3 q11EdgeS002G025082P07LogP3 q11EdgeS002G025082P07LogP4 q11EdgeS002G025082P07LogP3_exact hBridge19
theorem q11EdgeS002G025082P07LogP5_exact : (q11EdgeS002G025082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P07LogP5 := by
  have hBridge1 : q11EdgeS002G025082P07LogP5 = N3.frac (110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001) (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001) := rfl
  have hBridge2 : q11EdgeS002G025082P07LogP4 = N3.frac (2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401) (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001) := rfl
  have hBridge3 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt4 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge8 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge10 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge9.trans hBridge8
  have hInt11 : (253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2716380128030071777776282130526961318133420156261175225889692292056977048908557531572354401 : Int) * (40597345356428914148601 : Int) * (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 : Int) = (110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001 : Int) * 253487134525625467275143118724650947620120581451387753524539828642196712716964652422734400389660001 * 3990147779127764259915001 := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogP4 * (q11EdgeS002G025082P07LogY ^ 2)) = N3.frac (110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001) (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001 : Int) * 1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 = (110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001 : Int) * 1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 := rfl
  have hBridge19 : (q11EdgeS002G025082P07LogP4 * (q11EdgeS002G025082P07LogY ^ 2)) = q11EdgeS002G025082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 4 q11EdgeS002G025082P07LogP4 q11EdgeS002G025082P07LogP5 q11EdgeS002G025082P07LogP4_exact hBridge19
theorem q11EdgeS002G025082P07LogP6_exact : (q11EdgeS002G025082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P07LogP6 := by
  have hBridge1 : q11EdgeS002G025082P07LogP6 = N3.frac (4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601) (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001) := rfl
  have hBridge2 : q11EdgeS002G025082P07LogP5 = N3.frac (110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001) (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001) := rfl
  have hBridge3 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hInt4 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge8 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge10 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge9.trans hBridge8
  have hInt11 : (1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110277822176977413785743304970584351424581585334429272988722124692612464106095903518952156809380894320733950343001 : Int) * (40597345356428914148601 : Int) * (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 : Int) = (4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601 : Int) * 1011451126864885272974390333002318529061696755922950302496885672253040514313862270366038136700417176906336399380643549575001 * 3990147779127764259915001 := rfl
  have hBridge15 : (q11EdgeS002G025082P07LogP5 * (q11EdgeS002G025082P07LogY ^ 2)) = N3.frac (4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601) (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601 : Int) * 4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 = (4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601 : Int) * 4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 := rfl
  have hBridge19 : (q11EdgeS002G025082P07LogP5 * (q11EdgeS002G025082P07LogY ^ 2)) = q11EdgeS002G025082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07LogY ^ 2) 5 q11EdgeS002G025082P07LogP5 q11EdgeS002G025082P07LogP6 q11EdgeS002G025082P07LogP5_exact hBridge19
def q11EdgeS002G025082P07LogPositive : QI := ⟨((539554945999 : Rat) / 1099511627776), ((269777473001 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P07LogPositive_exact : logPos q11EdgeS002G025082P07LogArgument q11EdgeS002G025082P07LogK = q11EdgeS002G025082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P07LogArgument q11EdgeS002G025082P07LogK q11EdgeS002G025082P07LogDown q11EdgeS002G025082P07LogUp q11EdgeS002G025082P07LogY q11EdgeS002G025082P07LogH0 q11EdgeS002G025082P07LogP6 q11EdgeS002G025082P07LogPositive
    q11EdgeS002G025082P07LogDown_exact q11EdgeS002G025082P07LogUp_exact q11EdgeS002G025082P07LogY_exact q11EdgeS002G025082P07LogH0_exact q11EdgeS002G025082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P07LogDown = N3.frac (898023798475) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082P07LogUp = N3.frac (224505949619) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G025082P07LogY = N3.frac (-201487829301) (1997535426251) := rfl
  have hBridge7 : q11EdgeS002G025082P07LogH0 = N3.frac (35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092) (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035) := rfl
  have hBridge8 : q11EdgeS002G025082P07LogP6 = N3.frac (4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601) (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (898023798475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898023798474 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1997535426251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997535426250 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-201487829301 : Int) * 1 < (0 : Int) * 1997535426251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201487829300 rfl
  have hBridge16 : q11EdgeS002G025082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082P07LogY) = N3.frac (201487829301) (1997535426251) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-201487829301) (1997535426251))
  have hInt18 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-201487829301 : Int) * (35521588290815433181858411734761873508784645567192363401012836963474171262970289161033170440132617091379452608756542169785092 : Int) * (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 : Int) = (-7157167718040220347042658953564675657420954590012241242774034304606226991355797204712861946440279792310258265851957306572666776750580692 : Int) * 1997535426251 * 35400789440270984554103661655081148517159386457303260587390998528856418000985179462811334784514601191721773978322524235125035 := rfl
  have hBridge22 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0) = N3.frac (-7157167718040220347042658953564675657420954590012241242774034304606226991355797204712861946440279792310258265851957306572666776750580692) (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7157167718040220347042658953564675657420954590012241242774034304606226991355797204712861946440279792310258265851957306572666776750580692 : Int) * (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 : Int) = (-14314335436080440694085317907129351314841909180024482485548068609212453982711594409425723892880559584620516531703914613145333553501161384 : Int) * 1 * 70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) = N3.frac (-14314335436080440694085317907129351314841909180024482485548068609212453982711594409425723892880559584620516531703914613145333553501161384) (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8061732311105475880325193086481535770180524454623723187799275263207378363054164330185476558071354776841545932272162740565782947683174224986430106144917832416251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201487829301 : Int) * (4476986832073607537880147084833163305796403286060538144815533948740292703972832853892263198223388431492523464406459812986159685834291601 : Int) * (8061732311105475880325193086481535770180524454623723187799275263207378363054164330185476558071354776841545932272162740565782947683174224986430106144917832416251 : Int) = (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901 : Int) * 1997535426251 * 4035839467556196509712658163662354277115720865852457352348507719415987431644554715818438418223540799354733041732860234685437327897046996193934490001 := rfl
  have hBridge32 : ((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) = N3.frac (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901) (8061732311105475880325193086481535770180524454623723187799275263207378363054164330185476558071354776841545932272162740565782947683174224986430106144917832416251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1997535426251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-201487829301 : Int) * (-201487829301 : Int) * (3990147779127764259915001 : Int) = (40597345356428914148601 : Int) * 1997535426251 * 1997535426251 := rfl
  have hBridge37 : (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) = N3.frac (40597345356428914148601) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082P07LogY ^ 2) = (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogY) := pow_two q11EdgeS002G025082P07LogY
  have hBridge39 : (q11EdgeS002G025082P07LogY ^ 2) = N3.frac (40597345356428914148601) (3990147779127764259915001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3990147779127764259915001 - (40597345356428914148601 : Int) * 1) * (3990147779127764259915001 : Int) = (3949550433771335345766400 : Int) * 1 * 3990147779127764259915001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2)) = N3.frac (3949550433771335345766400) (3990147779127764259915001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8061732311105475880325193086481535770180524454623723187799275263207378363054164330185476558071354776841545932272162740565782947683174224986430106144917832416251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3990147779127764259915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7979709050584389503706943768658484535747035824957784921400022568316991680706009290249917384411619581600499646864375688734731290547667233694359961098661553766400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3949550433771335345766400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901 : Int) * 3990147779127764259915001 * (7979709050584389503706943768658484535747035824957784921400022568316991680706009290249917384411619581600499646864375688734731290547667233694359961098661553766400 : Int) = (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901 : Int) * 8061732311105475880325193086481535770180524454623723187799275263207378363054164330185476558071354776841545932272162740565782947683174224986430106144917832416251 * (3949550433771335345766400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))) = N3.frac (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901) (7979709050584389503706943768658484535747035824957784921400022568316991680706009290249917384411619581600499646864375688734731290547667233694359961098661553766400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7979709050584389503706943768658484535747035824957784921400022568316991680706009290249917384411619581600499646864375688734731290547667233694359961098661553766400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901 : Int) * (3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 : Int) = (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901 : Int) * 1 * 7979709050584389503706943768658484535747035824957784921400022568316991680706009290249917384411619581600499646864375688734731290547667233694359961098661553766400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2)))) = N3.frac (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901) (3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G025082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G025082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G025082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((224505949619 : Int) * 1099511627776 - (898023798475 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G025082P07LogUp - q11EdgeS002G025082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898023798475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (898023798475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (898023798475 : Int) = (1 : Int) * 1099511627776 * (898023798475 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082P07LogUp - q11EdgeS002G025082P07LogDown) / q11EdgeS002G025082P07LogDown) = N3.frac (1) (898023798475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14314335436080440694085317907129351314841909180024482485548068609212453982711594409425723892880559584620516531703914613145333553501161384 : Int) * 3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 - (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901 : Int) * 70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785) * (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) = (-5653518973078304532426308375290394750552606013079164361676628760260943121467353718764196329505193910094487936000736472588817052872446518213440070880282578476067 : Int) * 70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 * 3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) = N3.frac (-5653518973078304532426308375290394750552606013079164361676628760260943121467353718764196329505193910094487936000736472588817052872446518213440070880282578476067) (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5653518973078304532426308375290394750552606013079164361676628760260943121467353718764196329505193910094487936000736472588817052872446518213440070880282578476067 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400) * (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 : Int) = (261409300466080895085045200198471440804593313545600814281247793646516640634044592816792661094061932972493641466803617443928983507184519862261798636744970344516932107753961641 : Int) * 27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) + ((q11EdgeS002G025082P07LogK : Rat) * L2.lo)) = N3.frac (261409300466080895085045200198471440804593313545600814281247793646516640634044592816792661094061932972493641466803617443928983507184519862261798636744970344516932107753961641) (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14314335436080440694085317907129351314841909180024482485548068609212453982711594409425723892880559584620516531703914613145333553501161384 : Int) * 3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 + (902058358603671787459661967225637174222162569161521182474791522396954580318853870606449000728198414750383700454065924080671725854907533874546000901 : Int) * 70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785) * (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) = (-5653518973065675715405856970265959483011447092640054085708367463706296040153796354639732375316703624084293158194231100782460129935317114051471365406038934463453 : Int) * 70714331024193600836228894955422406143218611614694905449406206882339718855174959796180570831579637125639226356386363481964764535006293785 * 3989854525292194751853471884329242267873517912478892460700011284158495840353004645124958692205809790800249823432187844367365645273833616847179980549330776883200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) = N3.frac (-5653518973065675715405856970265959483011447092640054085708367463706296040153796354639732375316703624084293158194231100782460129935317114051471365406038934463453) (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898023798475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5653518973065675715405856970265959483011447092640054085708367463706296040153796354639732375316703624084293158194231100782460129935317114051471365406038934463453 : Int) * 898023798475 + (1 : Int) * 27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400) * (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) = (-5653518973034575223721256168948677552177142210745576934572250689621379627617060691285383727617994081435231161089676305744209053133227401462446835080458845594589 : Int) * 27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 * 898023798475 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) + ((q11EdgeS002G025082P07LogUp - q11EdgeS002G025082P07LogDown) / q11EdgeS002G025082P07LogDown)) = N3.frac (-5653518973034575223721256168948677552177142210745576934572250689621379627617060691285383727617994081435231161089676305744209053133227401462446835080458845594589) (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5653518973034575223721256168948677552177142210745576934572250689621379627617060691285383727617994081435231161089676305744209053133227401462446835080458845594589 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400) * (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 : Int) = (261409300466914965457302074054420128579984665350789796729434528723934314528453641020602820257912161495273706731629454300393555431455997211763690637262635601005889700982212439 : Int) * 27928981677045363262974303190304695875114625387352247224900078989109470882471032515874710845440668535601748764025314910571559516916835317930259863845315438182400 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) + ((q11EdgeS002G025082P07LogUp - q11EdgeS002G025082P07LogDown) / q11EdgeS002G025082P07LogDown)) + ((q11EdgeS002G025082P07LogK : Rat) * L2.hi)) = N3.frac (261409300466914965457302074054420128579984665350789796729434528723934314528453641020602820257912161495273706731629454300393555431455997211763690637262635601005889700982212439) (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539554945999 : Int) * 532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 ≤ (261409300466080895085045200198471440804593313545600814281247793646516640634044592816792661094061932972493641466803617443928983507184519862261798636744970344516932107753961641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259305351909952159066832096256152972992895545276053385296387996738839492952175784607435888307281555694174376111099985597584253701018078560585615456533586190236995208574140416 rfl
  have hInt115 : (261409300466080895085045200198471440804593313545600814281247793646516640634044592816792661094061932972493641466803617443928983507184519862261798636744970344516932107753961641 : Int) * 1099511627776 < ((539554945999 : Int)+1) * 532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273397698265626211274932414667322213834089344466840734441238631929172570693588232800452731028668695610485443759377975190600093774354909528599333728748461809763004791425859583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) + ((q11EdgeS002G025082P07LogK : Rat) * L2.lo))) = N3.frac (539554945999) 1099511627776 := root129_rdn_cert (539554945999 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539554946002 : Int)-1) * 532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 < (261409300466914965457302074054420128579984665350789796729434528723934314528453641020602820257912161495273706731629454300393555431455997211763690637262635601005889700982212439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110969324238685062542542511060940098095339900697155810403518741676049101814804857322266508186874509257027135562920408951976222229411438663146877891223800090066304826725105663 rfl
  have hInt119 : (261409300466914965457302074054420128579984665350789796729434528723934314528453641020602820257912161495273706731629454300393555431455997211763690637262635601005889700982212439 : Int) * 1099511627776 ≤ (539554946002 : Int) * 532703050175578370341764510923475186826984889742894119737626628668012063645764017407888619335950251304659819870477960788184347475372988089184949185282048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421733725936893307799221999862535088731644989045738309334107886991962961830959160085622111149075742047632684307557551836208125245961549426038071294058247909933695173274894336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) + ((q11EdgeS002G025082P07LogUp - q11EdgeS002G025082P07LogDown) / q11EdgeS002G025082P07LogDown)) + ((q11EdgeS002G025082P07LogK : Rat) * L2.hi))) = N3.frac (539554946002) 1099511627776 := root129_rup_cert (539554946002 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082P07LogPositive.lo = N3.frac (539554945999) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G025082P07LogPositive.hi = N3.frac (269777473001) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539554945999 : Int) * 1099511627776 = (539554945999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) + ((q11EdgeS002G025082P07LogK : Rat) * L2.lo))) = q11EdgeS002G025082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539554946002 : Int) * 549755813888 = (269777473001 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082P07LogY * q11EdgeS002G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P07LogY) * q11EdgeS002G025082P07LogP6) / ((1 : Rat) - (q11EdgeS002G025082P07LogY ^ 2))))) + ((q11EdgeS002G025082P07LogUp - q11EdgeS002G025082P07LogDown) / q11EdgeS002G025082P07LogDown)) + ((q11EdgeS002G025082P07LogK : Rat) * L2.hi))) = q11EdgeS002G025082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082P07LogValue : QI := ⟨((539554945999 : Rat) / 1099511627776), ((269777473001 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P07LogValue_exact : logI q11EdgeS002G025082P07LogArgument = q11EdgeS002G025082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P07LogArgument q11EdgeS002G025082P07LogK q11EdgeS002G025082P07LogPositive q11EdgeS002G025082P07LogValue q11EdgeS002G025082P07LogK_exact q11EdgeS002G025082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P07LogArgument = N3.frac (646504384533537548267991900635843703725209) (395779649386392768251816028843363281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395779649386392768251816028843363281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395779649386392768251816028843363281640624 rfl
  have hInt7 : (0 : Int) * 395779649386392768251816028843363281640625 < (646504384533537548267991900635843703725209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646504384533537548267991900635843703725208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P07LogPositive.lo = N3.frac (539554945999) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G025082P07LogPositive.hi = N3.frac (269777473001) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082P07LogValue.lo = N3.frac (539554945999) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G025082P07LogValue.hi = N3.frac (269777473001) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (539554945999 : Int) * 1099511627776 = (539554945999 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G025082P07LogPositive.lo = q11EdgeS002G025082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269777473001 : Int) * 549755813888 = (269777473001 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082P07LogPositive.hi = q11EdgeS002G025082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P07AtanMagnitude : Rat := ((795633667241504079547 : Rat) / 116066584706250000000)
def q11EdgeS002G025082P07AtanReduced : Rat := ((116066584706250000000 : Rat) / 795633667241504079547)
def q11EdgeS002G025082P07AtanRatio : Rat := ((-331367328416504079547 : Rat) / 3298601253672266318188)
def q11EdgeS002G025082P07AtanDown : Rat := ((-55226776843 : Rat) / 549755813888)
def q11EdgeS002G025082P07AtanUp : Rat := ((-110453553685 : Rat) / 1099511627776)
def q11EdgeS002G025082P07AtanIndex : Nat := 1
theorem q11EdgeS002G025082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P07AtanArgument = q11EdgeS002G025082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P07AtanArgument = N3.frac (795633667241504079547) (116066584706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116066584706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116066584706249999999 rfl
  have hInt5 : (0 : Int) * 116066584706250000000 ≤ (795633667241504079547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795633667241504079547 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P07AtanMagnitude = N3.frac (795633667241504079547) (116066584706250000000) := rfl
  have hInt8 : (116066584706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116066584706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (795633667241504079547 : Int) * 116066584706250000000 = (795633667241504079547 : Int) * 116066584706250000000 := rfl
  have hBridge11 : q11EdgeS002G025082P07AtanArgument = q11EdgeS002G025082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P07AtanMagnitude = q11EdgeS002G025082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P07AtanMagnitude = N3.frac (795633667241504079547) (116066584706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116066584706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116066584706249999999 rfl
  have hInt5 : (1 : Int) * 116066584706250000000 < (795633667241504079547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679567082535254079546 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116066584706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116066584706250000000 * (795633667241504079547 : Int) = (116066584706250000000 : Int) * 1 * (795633667241504079547 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P07AtanMagnitude) = N3.frac (116066584706250000000) (795633667241504079547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P07AtanReduced = N3.frac (116066584706250000000) (795633667241504079547) := rfl
  have hInt14 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116066584706250000000 : Int) * 795633667241504079547 = (116066584706250000000 : Int) * 795633667241504079547 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P07AtanMagnitude) = q11EdgeS002G025082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P07AtanIndex_exact : atIdx q11EdgeS002G025082P07AtanReduced = q11EdgeS002G025082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P07AtanReduced = N3.frac (116066584706250000000) (795633667241504079547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (795633667241504079547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795633667241504079546 rfl
  have hInt12 : (1 : Int) * 795633667241504079547 ≤ (116066584706250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132899010408495920453 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G025082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (795633667241504079547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795633667241504079546 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (116066584706250000000 : Int) * 8 < (3 : Int) * 795633667241504079547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458368324074512238640 rfl
  have hBridge25 : q11EdgeS002G025082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G025082P07AtanIndex]
theorem q11EdgeS002G025082P07AtanRatio_exact : (q11EdgeS002G025082P07AtanReduced - (q11EdgeS002G025082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P07AtanReduced * ((q11EdgeS002G025082P07AtanIndex : Rat) / 4)) = q11EdgeS002G025082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P07AtanReduced = N3.frac (116066584706250000000) (795633667241504079547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G025082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G025082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G025082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3182534668966016318188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116066584706250000000 : Int) * 4 - (1 : Int) * 795633667241504079547) * (3182534668966016318188 : Int) = (-331367328416504079547 : Int) * 795633667241504079547 * 4 := rfl
  have hBridge16 : (q11EdgeS002G025082P07AtanReduced - ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-331367328416504079547) (3182534668966016318188) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116066584706250000000 : Int) * (1 : Int) * (795633667241504079547 : Int) = (29016646176562500000 : Int) * 795633667241504079547 * 4 := rfl
  have hBridge22 : (q11EdgeS002G025082P07AtanReduced * ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (29016646176562500000) (795633667241504079547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 795633667241504079547 + (29016646176562500000 : Int) * 1) * (795633667241504079547 : Int) = (824650313418066579547 : Int) * 1 * 795633667241504079547 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P07AtanReduced * ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (824650313418066579547) (795633667241504079547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3182534668966016318188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (795633667241504079547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3298601253672266318188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (824650313418066579547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-331367328416504079547 : Int) * 795633667241504079547 * (3298601253672266318188 : Int) = (-331367328416504079547 : Int) * 3182534668966016318188 * (824650313418066579547 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P07AtanReduced - ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P07AtanReduced * ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-331367328416504079547) (3298601253672266318188) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P07AtanRatio = N3.frac (-331367328416504079547) (3298601253672266318188) := rfl
  have hInt35 : (3298601253672266318188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3298601253672266318188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-331367328416504079547 : Int) * 3298601253672266318188 = (-331367328416504079547 : Int) * 3298601253672266318188 := rfl
  have hBridge38 : ((q11EdgeS002G025082P07AtanReduced - ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P07AtanReduced * ((q11EdgeS002G025082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P07AtanDown_exact : rdn q11EdgeS002G025082P07AtanRatio = q11EdgeS002G025082P07AtanDown := by
  have hBridge1 : q11EdgeS002G025082P07AtanRatio = N3.frac (-331367328416504079547) (3298601253672266318188) := rfl
  have hInt2 : 0 < (3298601253672266318188 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-110453553686 : Int) * 3298601253672266318188 ≤ (-331367328416504079547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2181791419201257543496 rfl
  have hInt4 : (-331367328416504079547 : Int) * 1099511627776 < ((-110453553686 : Int)+1) * 3298601253672266318188 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116809834471008774691 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P07AtanRatio) = N3.frac (-110453553686) 1099511627776 := root129_rdn_cert (-110453553686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110453553686 : Int) * 549755813888 = (-55226776843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P07AtanRatio) = q11EdgeS002G025082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P07AtanUp_exact : rup q11EdgeS002G025082P07AtanRatio = q11EdgeS002G025082P07AtanUp := by
  have hBridge1 : q11EdgeS002G025082P07AtanRatio = N3.frac (-331367328416504079547) (3298601253672266318188) := rfl
  have hInt2 : 0 < (3298601253672266318188 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-110453553685 : Int)-1) * 3298601253672266318188 < (-331367328416504079547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181791419201257543495 rfl
  have hInt4 : (-331367328416504079547 : Int) * 1099511627776 ≤ (-110453553685 : Int) * 3298601253672266318188 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1116809834471008774692 rfl
  have hBridge5 : (rup q11EdgeS002G025082P07AtanRatio) = N3.frac (-110453553685) 1099511627776 := root129_rup_cert (-110453553685 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P07AtanUp = N3.frac (-110453553685) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110453553685 : Int) * 1099511627776 = (-110453553685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P07AtanRatio) = q11EdgeS002G025082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P07AtanH0 : Rat := ((1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G025082P07AtanH1 : Rat := ((1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G025082P07AtanH2 : Rat := ((2713544017764595111559980780463604992193042680800224457748239755513855691 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G025082P07AtanH3 : Rat := ((8972648452699229719372297318369148978399567968015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G025082P07AtanH4 : Rat := ((3297096032016031541022143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G025082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P07AtanP1 : Rat := ((3049996880466521046649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G025082P07AtanP2 : Rat := ((9302480970855509873685210797206478434129201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G025082P07AtanP3 : Rat := ((28372537941708479204505005164842250263746310571346281453414097449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G025082P07AtanP4 : Rat := ((86536152213128869539939451566876474922066781724136500940071542980126840796319160898401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G025082P07AtanP5 : Rat := ((263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G025082P07AtanP6 : Rat := ((805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G025082P07AtanH6_exact : hsum (-q11EdgeS002G025082P07AtanDown ^ 2) 6 0 = q11EdgeS002G025082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge8 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (-3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P07AtanH5_exact : hsum (-q11EdgeS002G025082P07AtanDown ^ 2) 5 1 = q11EdgeS002G025082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge8 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (-3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3049996880466521046649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH6)) = q11EdgeS002G025082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P07AtanDown ^ 2) 5 0 q11EdgeS002G025082P07AtanH6 q11EdgeS002G025082P07AtanH5 q11EdgeS002G025082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc114e591cdac0e5 : q11EdgeS002G025082P07AtanH4 = N3.frac (3297096032016031541022143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanH4_exact : hsum (-q11EdgeS002G025082P07AtanDown ^ 2) 4 2 = q11EdgeS002G025082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge8 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (-3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P07AtanH4 = N3.frac (3297096032016031541022143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc114e591cdac0e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3049996880466521046649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3049996880466521046649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH5) = N3.frac (-3049996880466521046649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3049996880466521046649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3297096032016031541022143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH5)) = N3.frac (3297096032016031541022143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3297096032016031541022143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3297096032016031541022143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH5)) = q11EdgeS002G025082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P07AtanDown ^ 2) 4 1 q11EdgeS002G025082P07AtanH5 q11EdgeS002G025082P07AtanH4 q11EdgeS002G025082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5fa48bf087f80521 : q11EdgeS002G025082P07AtanH3 = N3.frac (8972648452699229719372297318369148978399567968015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanH3_exact : hsum (-q11EdgeS002G025082P07AtanDown ^ 2) 3 3 = q11EdgeS002G025082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge8 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (-3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P07AtanH3 = N3.frac (8972648452699229719372297318369148978399567968015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5fa48bf087f80521
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P07AtanH4 = N3.frac (3297096032016031541022143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc114e591cdac0e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3049996880466521046649 : Int) * (3297096032016031541022143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10056132612247441001857512008978886531644948807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH4) = N3.frac (-10056132612247441001857512008978886531644948807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10056132612247441001857512008978886531644948807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8972648452699229719372297318369148978399567968015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH4)) = N3.frac (8972648452699229719372297318369148978399567968015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8972648452699229719372297318369148978399567968015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8972648452699229719372297318369148978399567968015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH4)) = q11EdgeS002G025082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P07AtanDown ^ 2) 3 2 q11EdgeS002G025082P07AtanH4 q11EdgeS002G025082P07AtanH3 q11EdgeS002G025082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2ca618a4cf26c74 : q11EdgeS002G025082P07AtanH2 = N3.frac (2713544017764595111559980780463604992193042680800224457748239755513855691) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanH2_exact : hsum (-q11EdgeS002G025082P07AtanDown ^ 2) 2 4 = q11EdgeS002G025082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge8 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (-3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P07AtanH2 = N3.frac (2713544017764595111559980780463604992193042680800224457748239755513855691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e2ca618a4cf26c74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P07AtanH3 = N3.frac (8972648452699229719372297318369148978399567968015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5fa48bf087f80521
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3049996880466521046649 : Int) * (8972648452699229719372297318369148978399567968015 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3909507112893629652836508199619417395519294435849723619223967422133105 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH3) = N3.frac (-3909507112893629652836508199619417395519294435849723619223967422133105) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3909507112893629652836508199619417395519294435849723619223967422133105 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2713544017764595111559980780463604992193042680800224457748239755513855691 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH3)) = N3.frac (2713544017764595111559980780463604992193042680800224457748239755513855691) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2713544017764595111559980780463604992193042680800224457748239755513855691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2713544017764595111559980780463604992193042680800224457748239755513855691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH3)) = q11EdgeS002G025082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P07AtanDown ^ 2) 2 3 q11EdgeS002G025082P07AtanH3 q11EdgeS002G025082P07AtanH2 q11EdgeS002G025082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a9c8f0f8754221c : q11EdgeS002G025082P07AtanH1 = N3.frac (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanH1_exact : hsum (-q11EdgeS002G025082P07AtanDown ^ 2) 1 5 = q11EdgeS002G025082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge8 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (-3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P07AtanH1 = N3.frac (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a9c8f0f8754221c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P07AtanH2 = N3.frac (2713544017764595111559980780463604992193042680800224457748239755513855691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e2ca618a4cf26c74
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3049996880466521046649 : Int) * (2713544017764595111559980780463604992193042680800224457748239755513855691 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-8276300789190605060016864874014631332585409426557120244734672610712059942799959905786865129459 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH2) = N3.frac (-8276300789190605060016864874014631332585409426557120244734672610712059942799959905786865129459) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-8276300789190605060016864874014631332585409426557120244734672610712059942799959905786865129459 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH2)) = N3.frac (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH2)) = q11EdgeS002G025082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P07AtanDown ^ 2) 1 4 q11EdgeS002G025082P07AtanH2 q11EdgeS002G025082P07AtanH1 q11EdgeS002G025082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0bb86da6fa3af56d : q11EdgeS002G025082P07AtanH0 = N3.frac (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanH0_exact : hsum (-q11EdgeS002G025082P07AtanDown ^ 2) 0 6 = q11EdgeS002G025082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge8 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (-3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P07AtanH0 = N3.frac (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bb86da6fa3af56d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P07AtanH1 = N3.frac (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a9c8f0f8754221c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3049996880466521046649 : Int) * (1368434093456708471483649469180579505032438989748629235385194488680952997689253519601200417466381 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-4173719716166992558644298970501440767193240436595762952396395480975043477916735020225444747951018610724511804890207269 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH1) = N3.frac (-4173719716166992558644298970501440767193240436595762952396395480975043477916735020225444747951018610724511804890207269) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-4173719716166992558644298970501440767193240436595762952396395480975043477916735020225444747951018610724511804890207269 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH1)) = N3.frac (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P07AtanDown ^ 2)) * q11EdgeS002G025082P07AtanH1)) = q11EdgeS002G025082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P07AtanDown ^ 2) 0 5 q11EdgeS002G025082P07AtanH1 q11EdgeS002G025082P07AtanH0 q11EdgeS002G025082P07AtanH1_exact hBridge33
theorem q11EdgeS002G025082P07AtanP0_exact : (q11EdgeS002G025082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_660e09857d5427f8 : q11EdgeS002G025082P07AtanP1 = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanP1_exact : (q11EdgeS002G025082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P07AtanP1 = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_660e09857d5427f8
  have hBridge2 : q11EdgeS002G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge10 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3049996880466521046649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07AtanP0 * (q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3049996880466521046649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3049996880466521046649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P07AtanP0 * (q11EdgeS002G025082P07AtanDown ^ 2)) = q11EdgeS002G025082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07AtanDown ^ 2) 0 q11EdgeS002G025082P07AtanP0 q11EdgeS002G025082P07AtanP1 q11EdgeS002G025082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b3a58e2fe388c8d2 : q11EdgeS002G025082P07AtanP2 = N3.frac (9302480970855509873685210797206478434129201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanP2_exact : (q11EdgeS002G025082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P07AtanP2 = N3.frac (9302480970855509873685210797206478434129201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3a58e2fe388c8d2
  have hBridge2 : q11EdgeS002G025082P07AtanP1 = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_660e09857d5427f8
  have hBridge3 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge10 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3049996880466521046649 : Int) * (3049996880466521046649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9302480970855509873685210797206478434129201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07AtanP1 * (q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (9302480970855509873685210797206478434129201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9302480970855509873685210797206478434129201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9302480970855509873685210797206478434129201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P07AtanP1 * (q11EdgeS002G025082P07AtanDown ^ 2)) = q11EdgeS002G025082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07AtanDown ^ 2) 1 q11EdgeS002G025082P07AtanP1 q11EdgeS002G025082P07AtanP2 q11EdgeS002G025082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e950d717b3c11234 : q11EdgeS002G025082P07AtanP3 = N3.frac (28372537941708479204505005164842250263746310571346281453414097449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanP3_exact : (q11EdgeS002G025082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P07AtanP3 = N3.frac (28372537941708479204505005164842250263746310571346281453414097449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e950d717b3c11234
  have hBridge2 : q11EdgeS002G025082P07AtanP2 = N3.frac (9302480970855509873685210797206478434129201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3a58e2fe388c8d2
  have hBridge3 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge10 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9302480970855509873685210797206478434129201 : Int) * (3049996880466521046649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (28372537941708479204505005164842250263746310571346281453414097449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07AtanP2 * (q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (28372537941708479204505005164842250263746310571346281453414097449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28372537941708479204505005164842250263746310571346281453414097449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (28372537941708479204505005164842250263746310571346281453414097449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P07AtanP2 * (q11EdgeS002G025082P07AtanDown ^ 2)) = q11EdgeS002G025082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07AtanDown ^ 2) 2 q11EdgeS002G025082P07AtanP2 q11EdgeS002G025082P07AtanP3 q11EdgeS002G025082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05b635aa5ffc4fce : q11EdgeS002G025082P07AtanP4 = N3.frac (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanP4_exact : (q11EdgeS002G025082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P07AtanP4 = N3.frac (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_05b635aa5ffc4fce
  have hBridge2 : q11EdgeS002G025082P07AtanP3 = N3.frac (28372537941708479204505005164842250263746310571346281453414097449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e950d717b3c11234
  have hBridge3 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge10 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28372537941708479204505005164842250263746310571346281453414097449 : Int) * (3049996880466521046649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07AtanP3 * (q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P07AtanP3 * (q11EdgeS002G025082P07AtanDown ^ 2)) = q11EdgeS002G025082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07AtanDown ^ 2) 3 q11EdgeS002G025082P07AtanP3 q11EdgeS002G025082P07AtanP4 q11EdgeS002G025082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_afeb64a16cb259fe : q11EdgeS002G025082P07AtanP5 = N3.frac (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanP5_exact : (q11EdgeS002G025082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P07AtanP5 = N3.frac (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_afeb64a16cb259fe
  have hBridge2 : q11EdgeS002G025082P07AtanP4 = N3.frac (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_05b635aa5ffc4fce
  have hBridge3 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge10 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86536152213128869539939451566876474922066781724136500940071542980126840796319160898401 : Int) * (3049996880466521046649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07AtanP4 * (q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P07AtanP4 * (q11EdgeS002G025082P07AtanDown ^ 2)) = q11EdgeS002G025082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07AtanDown ^ 2) 4 q11EdgeS002G025082P07AtanP4 q11EdgeS002G025082P07AtanP5 q11EdgeS002G025082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f041a8495db4041 : q11EdgeS002G025082P07AtanP6 = N3.frac (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanP6_exact : (q11EdgeS002G025082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P07AtanP6 = N3.frac (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2f041a8495db4041
  have hBridge2 : q11EdgeS002G025082P07AtanP5 = N3.frac (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_afeb64a16cb259fe
  have hBridge3 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55226776843 : Int) * (-55226776843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3049996880466521046649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P07AtanDown ^ 2) = (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanDown) := pow_two q11EdgeS002G025082P07AtanDown
  have hBridge10 : (q11EdgeS002G025082P07AtanDown ^ 2) = N3.frac (3049996880466521046649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263934994297619083438188420604775087910768183510595544277554458270479515089059318599417654557855469670508249 : Int) * (3049996880466521046649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P07AtanP5 * (q11EdgeS002G025082P07AtanDown ^ 2)) = N3.frac (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P07AtanP5 * (q11EdgeS002G025082P07AtanDown ^ 2)) = q11EdgeS002G025082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P07AtanDown ^ 2) 5 q11EdgeS002G025082P07AtanP5 q11EdgeS002G025082P07AtanP6 q11EdgeS002G025082P07AtanP5_exact hBridge19
def q11EdgeS002G025082P07AtanSeries : QI := ⟨((-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541 : Rat) / (6435 * 2 ^ 507)), ((-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G025082P07AtanShifted : QI := ⟨((37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971 : Rat) / (613689422607421875 * 2 ^ 507)), ((37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G025082P07AtanPositive : QI := ⟨((366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883 : Rat) / (613689422607421875 * 2 ^ 507)), ((366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G025082P07AtanValue : QI := ⟨((195979521757 : Rat) / 137438953472), ((783918087029 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2c64f717a0b1ef9a : q11EdgeS002G025082P07AtanSeries.lo = N3.frac (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_646fd2d98ed59829 : q11EdgeS002G025082P07AtanSeries.hi = N3.frac (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanSeries_exact : atser q11EdgeS002G025082P07AtanRatio = q11EdgeS002G025082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P07AtanRatio q11EdgeS002G025082P07AtanDown q11EdgeS002G025082P07AtanUp q11EdgeS002G025082P07AtanH0 q11EdgeS002G025082P07AtanP6 q11EdgeS002G025082P07AtanSeries
    q11EdgeS002G025082P07AtanDown_exact q11EdgeS002G025082P07AtanUp_exact q11EdgeS002G025082P07AtanH0_exact q11EdgeS002G025082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P07AtanDown = N3.frac (-55226776843) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P07AtanUp = N3.frac (-110453553685) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P07AtanH0 = N3.frac (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bb86da6fa3af56d
  have hBridge7 : q11EdgeS002G025082P07AtanP6 = N3.frac (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2f041a8495db4041
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-55226776843 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55226776842 rfl
  have hBridge11 : q11EdgeS002G025082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-55226776843 : Int) * (1244081836585610108886355691402048244577732899651749587488205539565529422243114897149378510206803108890029462928029723611 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-68706629963543082548471697016583892196414339615926486882728432228101900577371226918077623819330913075108286576821438915535665140073 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanH0) = N3.frac (-68706629963543082548471697016583892196414339615926486882728432228101900577371226918077623819330913075108286576821438915535665140073) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G025082P07AtanDown) = N3.frac (55226776843) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-55226776843) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (55226776843 : Int) * (805000909253687225701957457110991454706580589689956416677414488252733245555984141581611757980224038952204246499818103491268307601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (44457605573765478088761778512148468551560268270402569582239493460948743937127457650374589630238757406357523464402418241603754022918707683643 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G025082P07AtanDown) * q11EdgeS002G025082P07AtanP6) = N3.frac (44457605573765478088761778512148468551560268270402569582239493460948743937127457650374589630238757406357523464402418241603754022918707683643) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (44457605573765478088761778512148468551560268270402569582239493460948743937127457650374589630238757406357523464402418241603754022918707683643 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (44457605573765478088761778512148468551560268270402569582239493460948743937127457650374589630238757406357523464402418241603754022918707683643 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G025082P07AtanDown) * q11EdgeS002G025082P07AtanP6) / (13 : Rat)) = N3.frac (44457605573765478088761778512148468551560268270402569582239493460948743937127457650374589630238757406357523464402418241603754022918707683643) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-68706629963543082548471697016583892196414339615926486882728432228101900577371226918077623819330913075108286576821438915535665140073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (44457605573765478088761778512148468551560268270402569582239493460948743937127457650374589630238757406357523464402418241603754022918707683643 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanH0) - (((-q11EdgeS002G025082P07AtanDown) * q11EdgeS002G025082P07AtanP6) / (13 : Rat))) = N3.frac (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-68706629963543082548471697016583892196414339615926486882728432228101900577371226918077623819330913075108286576821438915535665140073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (44457605573765478088761778512148468551560268270402569582239493460948743937127457650374589630238757406357523464402418241603754022918707683643 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-269948961560292915055091286208426978275499714247536815282974904460101638000946224635548229183866831164688109218031344799215837928697978947969577745585716971 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanH0) + (((-q11EdgeS002G025082P07AtanDown) * q11EdgeS002G025082P07AtanP6) / (13 : Rat))) = N3.frac (-269948961560292915055091286208426978275499714247536815282974904460101638000946224635548229183866831164688109218031344799215837928697978947969577745585716971) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-110453553685 : Int) * 549755813888 - (-55226776843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G025082P07AtanUp - q11EdgeS002G025082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-269948961560292915055091286208426978275499714247536815282974904460101638000946224635548229183866831164688109218031344799215837928697978947969577745585716971 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanH0) + (((-q11EdgeS002G025082P07AtanDown) * q11EdgeS002G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P07AtanUp - q11EdgeS002G025082P07AtanDown)) = N3.frac (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G025082P07AtanSeries.lo = N3.frac (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c64f717a0b1ef9a
  have hBridge53 : q11EdgeS002G025082P07AtanSeries.hi = N3.frac (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_646fd2d98ed59829
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanH0) - (((-q11EdgeS002G025082P07AtanDown) * q11EdgeS002G025082P07AtanP6) / (13 : Rat))) = q11EdgeS002G025082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G025082P07AtanDown * q11EdgeS002G025082P07AtanH0) + (((-q11EdgeS002G025082P07AtanDown) * q11EdgeS002G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P07AtanUp - q11EdgeS002G025082P07AtanDown)) = q11EdgeS002G025082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_16306206194d7c4c : q11EdgeS002G025082P07AtanShifted.lo = N3.frac (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4445910b4aad94a2 : q11EdgeS002G025082P07AtanShifted.hi = N3.frac (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanShifted_exact : atanS q11EdgeS002G025082P07AtanReduced = q11EdgeS002G025082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P07AtanReduced q11EdgeS002G025082P07AtanRatio q11EdgeS002G025082P07AtanIndex q11EdgeS002G025082P07AtanSeries q11EdgeS002G025082P07AtanShifted
    q11EdgeS002G025082P07AtanIndex_exact q11EdgeS002G025082P07AtanRatio_exact q11EdgeS002G025082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G025082P07AtanSeries.lo = N3.frac (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c64f717a0b1ef9a
  have hBridge9 : q11EdgeS002G025082P07AtanSeries.hi = N3.frac (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_646fd2d98ed59829
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-269948961560336928084609314031734852436226741231402859948562603003988055099472563892045985366940702008422045587863638747445596322757166664452267266192523541 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G025082P07AtanSeries.lo) = N3.frac (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-269948961557840711451418994947569974103903153556924970916757974607101311458564722299207263392182972549793874497033604772144762291694535622347480563463405291 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G025082P07AtanSeries.hi) = N3.frac (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G025082P07AtanShifted.lo = N3.frac (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16306206194d7c4c
  have hBridge21 : q11EdgeS002G025082P07AtanShifted.hi = N3.frac (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4445910b4aad94a2
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G025082P07AtanSeries.lo) = q11EdgeS002G025082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G025082P07AtanSeries.hi) = q11EdgeS002G025082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G025082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_209be76c1948db52 : q11EdgeS002G025082P07AtanPositive.lo = N3.frac (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de0cb3a385bd4b8c : q11EdgeS002G025082P07AtanPositive.hi = N3.frac (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P07AtanPositive_exact : atanP q11EdgeS002G025082P07AtanMagnitude = q11EdgeS002G025082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P07AtanMagnitude q11EdgeS002G025082P07AtanReduced q11EdgeS002G025082P07AtanShifted q11EdgeS002G025082P07AtanPositive
    q11EdgeS002G025082P07AtanReduced_exact q11EdgeS002G025082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P07AtanMagnitude = N3.frac (795633667241504079547) (116066584706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116066584706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116066584706249999999 rfl
  have hInt7 : (1 : Int) * 116066584706250000000 < (795633667241504079547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679567082535254079546 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P07AtanShifted.lo = N3.frac (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16306206194d7c4c
  have hBridge24 : q11EdgeS002G025082P07AtanShifted.hi = N3.frac (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4445910b4aad94a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (37247559690517902212215187236305195883241118258151034292639611987204031712039755456933740160585500061528971632982436243767894161489645413093999839144525568322134102442757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P07AtanShifted.hi) = N3.frac (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (37247559690279844442574954021355715196737849458040808350867128558453397818787283870612331989351089381391272991193568727476760403037515247928810969432406655520359955102971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P07AtanShifted.lo) = N3.frac (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P07AtanPositive.lo = N3.frac (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_209be76c1948db52
  have hBridge46 : q11EdgeS002G025082P07AtanPositive.hi = N3.frac (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de0cb3a385bd4b8c
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P07AtanShifted.hi) = q11EdgeS002G025082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P07AtanShifted.lo) = q11EdgeS002G025082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P07AtanValue_exact : atanI q11EdgeS002G025082P07AtanArgument = q11EdgeS002G025082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P07AtanArgument q11EdgeS002G025082P07AtanMagnitude q11EdgeS002G025082P07AtanPositive q11EdgeS002G025082P07AtanValue
    q11EdgeS002G025082P07AtanMagnitude_exact q11EdgeS002G025082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P07AtanArgument = N3.frac (795633667241504079547) (116066584706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116066584706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116066584706249999999 rfl
  have hInt7 : (0 : Int) * 116066584706250000000 ≤ (795633667241504079547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795633667241504079547 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P07AtanPositive.lo = N3.frac (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_209be76c1948db52
  have hBridge10 : q11EdgeS002G025082P07AtanPositive.hi = N3.frac (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de0cb3a385bd4b8c
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1567836174056 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164999544862548717673555667265241927847231302217843193889473094301763421836387179230530987229645563470476380133211873429280332684640441306418017253221107423147272551006208 rfl
  have hInt13 : (366654731368014759094512083757441289484529403748195341228561949234067891317129846464951826728712200682867596900741285408196203485338830022995281898763798652930044324805883 : Int) * 1099511627776 < ((1567836174056 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92132639729878930440883733358361594424669229597185149864493946148659197546719275367538385867488143210016244529396147285371926176111176177690491963546892576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P07AtanPositive.lo) = N3.frac (1567836174056) 1099511627776 := root129_rdn_cert (1567836174056 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1567836174058 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169614647485577059802576626373794450076240155164342816532610693715709974780208171228161174567869643450812536784403386228608248186301529658860609659092448891136250147241983 rfl
  have hInt17 : (366654731368252816865437977895352908411604869551423584781693935321893666929152153253525347996862143635995642408015821457889800367104000291733732062779675653152361018229509 : Int) * 1099511627776 ≤ (1567836174058 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87517537106850588311862774249809072195660376650685527221356346734712644602898283369908198529264063229680087878204634486044010674450087825247899557675551108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G025082P07AtanPositive.hi) = N3.frac (1567836174058) 1099511627776 := root129_rup_cert (1567836174058 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P07AtanValue.lo = N3.frac (195979521757) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G025082P07AtanValue.hi = N3.frac (783918087029) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1567836174056 : Int) * 137438953472 = (195979521757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P07AtanPositive.lo) = q11EdgeS002G025082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1567836174058 : Int) * 549755813888 = (783918087029 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P07AtanPositive.hi) = q11EdgeS002G025082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P07 : EV := ⟨⟨((-190026737323 : Rat) / 274877906944), ((-760106949289 : Rat) / 1099511627776)⟩, ⟨((539554945999 : Rat) / 2199023255552), ((269777473001 : Rat) / 1099511627776)⟩, ⟨((195979521757 : Rat) / 137438953472), ((783918087029 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G025082P07AtU_exact : edge q11EdgeS002G025082P07U q11EdgeS002G025082Y = q11EdgeS002G025082P07 := by
  refine q11Edge082_exact q11EdgeS002G025082P07U q11EdgeS002G025082Y q11EdgeS002G025082P07LogArgument q11EdgeS002G025082P07AtanArgument q11EdgeS002G025082P07LogValue q11EdgeS002G025082P07AtanValue q11EdgeS002G025082P07
    q11EdgeS002G025082P07LogArgument_exact q11EdgeS002G025082P07AtanArgument_exact q11EdgeS002G025082P07LogValue_exact q11EdgeS002G025082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P07U = N3.frac (795633667241504079547) (629110204484391405625) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (629110204484391405625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629110204484391405624 rfl
  have hInt18 : (0 : Int) * 629110204484391405625 ≤ (795633667241504079547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795633667241504079547 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P07LogValue.lo = N3.frac (539554945999) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G025082P07LogValue.hi = N3.frac (269777473001) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (539554945999 : Int) * (2199023255552 : Int) = (539554945999 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.lo) = N3.frac (539554945999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (269777473001 : Int) * (1099511627776 : Int) = (269777473001 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.hi) = N3.frac (269777473001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P07AtanValue.lo = N3.frac (195979521757) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G025082P07AtanValue.hi = N3.frac (783918087029) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((539554945999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1659468309553 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1659468309553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (795633667241504079547 : Int) * (-1659468309553 : Int) * (1383427969966250818366896865280000 : Int) = (-1320328856800712887487013332012491 : Int) * 629110204484391405625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1320328856800712887487013332012491) (1383427969966250818366896865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4719664198847744331218944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (195979521757 : Int) * (4719664198847744331218944 : Int) = (1241630663902795050703125 : Int) * 4395529812991381 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.lo) = N3.frac (1241630663902795050703125) (4719664198847744331218944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4719664198847744331218944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1320328856800712887487013332012491 : Int) * 4719664198847744331218944 + (1241630663902795050703125 : Int) * 1383427969966250818366896865280000) * (1383427969966250818366896865280000 : Int) = (-956382076597525602224913332012491 : Int) * 1383427969966250818366896865280000 * 4719664198847744331218944 := rfl
  have hBridge57 : ((q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.lo)) = N3.frac (-956382076597525602224913332012491) (1383427969966250818366896865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((269777473001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829734154775 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.hi) - (1 : Rat)) = N3.frac (-829734154775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (629110204484391405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27668559399325016367337937305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (795633667241504079547 : Int) * (-829734154775 : Int) * (27668559399325016367337937305600 : Int) = (-26406577135966519729705776395477 : Int) * 629110204484391405625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.hi) - (1 : Rat))) = N3.frac (-26406577135966519729705776395477) (27668559399325016367337937305600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (783918087029 : Int) * (18878656795390977324875776 : Int) = (4966522655617515715078125 : Int) * 4395529812991381 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.hi) = N3.frac (4966522655617515715078125) (18878656795390977324875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27668559399325016367337937305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27668559399325016367337937305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-26406577135966519729705776395477 : Int) * 18878656795390977324875776 + (4966522655617515715078125 : Int) * 27668559399325016367337937305600) * (27668559399325016367337937305600 : Int) = (-19127641531893488697687276395477 : Int) * 27668559399325016367337937305600 * 18878656795390977324875776 := rfl
  have hBridge77 : ((q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.hi)) = N3.frac (-19127641531893488697687276395477) (27668559399325016367337937305600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1383427969966250818366896865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-760106949292 : Int) * 1383427969966250818366896865280000 ≤ (-956382076597525602224913332012491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 735019231611232887200806007209984 rfl
  have hInt80 : (-956382076597525602224913332012491 : Int) * 1099511627776 < ((-760106949292 : Int)+1) * 1383427969966250818366896865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648408738355017931166090858070015 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.lo))) = N3.frac (-760106949292) 1099511627776 := root129_rdn_cert (-760106949292 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27668559399325016367337937305600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-760106949289 : Int)-1) * 27668559399325016367337937305600 < (-19127641531893488697687276395477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22061098706961887645960239054847 rfl
  have hInt84 : (-19127641531893488697687276395477 : Int) * 1099511627776 ≤ (-760106949289 : Int) * 27668559399325016367337937305600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5607460692363128721377698250752 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.hi))) = N3.frac (-760106949289) 1099511627776 := root129_rup_cert (-760106949289 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P07.g.lo = N3.frac (-190026737323) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-760106949292 : Int) * 274877906944 = (-190026737323 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.lo))) = q11EdgeS002G025082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P07.g.hi = N3.frac (-760106949289) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-760106949289 : Int) * 1099511627776 = (-760106949289 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P07AtanValue.hi))) = q11EdgeS002G025082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P07.l.lo = N3.frac (539554945999) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (539554945999 : Int) * 2199023255552 = (539554945999 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.lo) = q11EdgeS002G025082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P07.l.hi = N3.frac (269777473001) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (269777473001 : Int) * 1099511627776 = (269777473001 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P07LogValue.hi) = q11EdgeS002G025082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P07.a.lo = N3.frac (195979521757) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (195979521757 : Int) * 137438953472 = (195979521757 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G025082P07AtanValue.lo = q11EdgeS002G025082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P07.a.hi = N3.frac (783918087029) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (783918087029 : Int) * 549755813888 = (783918087029 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G025082P07AtanValue.hi = q11EdgeS002G025082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P07_exact : edge (q11EdgeS002G025082X - pinnedEdge 7) q11EdgeS002G025082Y = q11EdgeS002G025082P07 := by
  rw [q11EdgeS002G025082P07U_exact]
  exact q11EdgeS002G025082P07AtU_exact

end Li2Lean.P0.Q11Data
end
