/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082P07U : Rat := ((800570049547551522203 : Rat) / 625239139313400625625)
def q11EdgeS000G025082P07LogArgument : Rat := ((641696198278446737245012327860822401973209 : Rat) / 390923981329361995753892625892141406640625)
def q11EdgeS000G025082P07AtanArgument : Rat := ((800570049547551522203 : Rat) / 27996322006250000000)
theorem q11EdgeS000G025082P07U_exact : q11EdgeS000G025082X - pinnedEdge 7 = q11EdgeS000G025082P07U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (36 : Int) * 5001913114507205005000) * (625239139313400625625 : Int) = (800570049547551522203 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 7) = N3.frac (800570049547551522203) (625239139313400625625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P07U = N3.frac (800570049547551522203) (625239139313400625625) := rfl
  have hInt9 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800570049547551522203 : Int) * 625239139313400625625 = (800570049547551522203 : Int) * 625239139313400625625 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 7) = q11EdgeS000G025082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P07LogArgument_exact : q11EdgeS000G025082P07U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P07LogArgument := by
  have hBridge1 : q11EdgeS000G025082P07U = N3.frac (800570049547551522203) (625239139313400625625) := rfl
  have hInt2 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800570049547551522203 : Int) * (800570049547551522203 : Int) * (390923981329361995753892625892141406640625 : Int) = (640912404232569099219973265360822401973209 : Int) * 625239139313400625625 * 625239139313400625625 := rfl
  have hBridge6 : (q11EdgeS000G025082P07U * q11EdgeS000G025082P07U) = N3.frac (640912404232569099219973265360822401973209) (390923981329361995753892625892141406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07U ^ 2) = (q11EdgeS000G025082P07U * q11EdgeS000G025082P07U) := pow_two q11EdgeS000G025082P07U
  have hBridge8 : (q11EdgeS000G025082P07U ^ 2) = N3.frac (640912404232569099219973265360822401973209) (390923981329361995753892625892141406640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((640912404232569099219973265360822401973209 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 390923981329361995753892625892141406640625) * (390923981329361995753892625892141406640625 : Int) = (641696198278446737245012327860822401973209 : Int) * 390923981329361995753892625892141406640625 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P07U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (641696198278446737245012327860822401973209) (390923981329361995753892625892141406640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P07LogArgument = N3.frac (641696198278446737245012327860822401973209) (390923981329361995753892625892141406640625) := rfl
  have hInt23 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641696198278446737245012327860822401973209 : Int) * 390923981329361995753892625892141406640625 = (641696198278446737245012327860822401973209 : Int) * 390923981329361995753892625892141406640625 := rfl
  have hBridge26 : ((q11EdgeS000G025082P07U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P07AtanArgument_exact : q11EdgeS000G025082P07U / q11EdgeS000G025082Y = q11EdgeS000G025082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P07U = N3.frac (800570049547551522203) (625239139313400625625) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27996322006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800570049547551522203 : Int) * 1000382622901441001 * (27996322006250000000 : Int) = (800570049547551522203 : Int) * 625239139313400625625 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P07U / q11EdgeS000G025082Y) = N3.frac (800570049547551522203) (27996322006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P07AtanArgument = N3.frac (800570049547551522203) (27996322006250000000) := rfl
  have hInt10 : (27996322006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27996322006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800570049547551522203 : Int) * 27996322006250000000 = (800570049547551522203 : Int) * 27996322006250000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P07U / q11EdgeS000G025082Y) = q11EdgeS000G025082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P07LogK : Int := 1
def q11EdgeS000G025082P07LogDown : Rat := ((225604102461 : Rat) / 274877906944)
def q11EdgeS000G025082P07LogUp : Rat := ((902416409845 : Rat) / 1099511627776)
def q11EdgeS000G025082P07LogY : Rat := ((-49273804483 : Rat) / 500482009405)
theorem q11EdgeS000G025082P07LogK_exact : logRed q11EdgeS000G025082P07LogArgument = q11EdgeS000G025082P07LogK := by
  have hBridge1 : q11EdgeS000G025082P07LogArgument = N3.frac (641696198278446737245012327860822401973209) (390923981329361995753892625892141406640625) := rfl
  have hInt2 : (390923981329361995753892625892141406640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-75837622409219964850878443338953216701436 : Int) * 641696198278446737245012327860822401973209 + (124486386895440178377533359169006430021997 : Int) * 390923981329361995753892625892141406640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P07LogArgument.num = (641696198278446737245012327860822401973209 : Int) ∧ q11EdgeS000G025082P07LogArgument.den = (390923981329361995753892625892141406640625 : Nat) := N3.canonical hInt2 (-75837622409219964850878443338953216701436) (124486386895440178377533359169006430021997) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641696198278446737245012327860822401973209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641696198278446737245012327860822401973209 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641696198278446737245012327860822401973209 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390923981329361995753892625892141406640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390923981329361995753892625892141406640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390923981329361995753892625892141406640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641696198278446737245012327860822401973209 : Int) * 1 * (390923981329361995753892625892141406640625 : Int) = (641696198278446737245012327860822401973209 : Int) * 390923981329361995753892625892141406640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P07LogArgument / pow2z (0 : Int)) = N3.frac (641696198278446737245012327860822401973209) (390923981329361995753892625892141406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390923981329361995753892625892141406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390923981329361995753892625892141406640624 rfl
  have hInt41 : (4 : Int) * 390923981329361995753892625892141406640625 < (641696198278446737245012327860822401973209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361392669517892228719466480013901579357126 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G025082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641696198278446737245012327860822401973209 : Int) - (Nat.log2 390923981329361995753892625892141406640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G025082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G025082P07LogDown_exact : rdn (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK) = q11EdgeS000G025082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogArgument = N3.frac (641696198278446737245012327860822401973209) (390923981329361995753892625892141406640625) := rfl
  have hInt10 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781847962658723991507785251784282813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641696198278446737245012327860822401973209 : Int) * 1 * (781847962658723991507785251784282813281250 : Int) = (641696198278446737245012327860822401973209 : Int) * 390923981329361995753892625892141406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK) = N3.frac (641696198278446737245012327860822401973209) (781847962658723991507785251784282813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781847962658723991507785251784282813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902416409844 : Int) * 781847962658723991507785251784282813281250 ≤ (641696198278446737245012327860822401973209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 474343542614559052535743663991395491628184 rfl
  have hInt18 : (641696198278446737245012327860822401973209 : Int) * 1099511627776 < ((902416409844 : Int)+1) * 781847962658723991507785251784282813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307504420044164938972041587792887321653065 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK)) = N3.frac (902416409844) 1099511627776 := root129_rdn_cert (902416409844 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P07LogDown = N3.frac (225604102461) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902416409844 : Int) * 274877906944 = (225604102461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK)) = q11EdgeS000G025082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P07LogUp_exact : rup (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK) = q11EdgeS000G025082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogArgument = N3.frac (641696198278446737245012327860822401973209) (390923981329361995753892625892141406640625) := rfl
  have hInt10 : (390923981329361995753892625892141406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781847962658723991507785251784282813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641696198278446737245012327860822401973209 : Int) * 1 * (781847962658723991507785251784282813281250 : Int) = (641696198278446737245012327860822401973209 : Int) * 390923981329361995753892625892141406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK) = N3.frac (641696198278446737245012327860822401973209) (781847962658723991507785251784282813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781847962658723991507785251784282813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902416409845 : Int)-1) * 781847962658723991507785251784282813281250 < (641696198278446737245012327860822401973209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474343542614559052535743663991395491628183 rfl
  have hInt18 : (641696198278446737245012327860822401973209 : Int) * 1099511627776 ≤ (902416409845 : Int) * 781847962658723991507785251784282813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307504420044164938972041587792887321653066 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK)) = N3.frac (902416409845) 1099511627776 := root129_rup_cert (902416409845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P07LogUp = N3.frac (902416409845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902416409845 : Int) * 1099511627776 = (902416409845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P07LogArgument / pow2z q11EdgeS000G025082P07LogK)) = q11EdgeS000G025082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P07LogY_exact : logCoordinate q11EdgeS000G025082P07LogDown = q11EdgeS000G025082P07LogY := by
  have hBridge1 : q11EdgeS000G025082P07LogDown = N3.frac (225604102461) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225604102461 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49273804483 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P07LogDown - (1 : Rat)) = N3.frac (-49273804483) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225604102461 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500482009405 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P07LogDown + (1 : Rat)) = N3.frac (500482009405) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49273804483 : Int) * 274877906944 * (500482009405 : Int) = (-49273804483 : Int) * 274877906944 * (500482009405 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P07LogDown - (1 : Rat)) / (q11EdgeS000G025082P07LogDown + (1 : Rat))) = N3.frac (-49273804483) (500482009405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P07LogDown = ((q11EdgeS000G025082P07LogDown - (1 : Rat)) / (q11EdgeS000G025082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P07LogDown = N3.frac (-49273804483) (500482009405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt23 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49273804483 : Int) * 500482009405 = (-49273804483 : Int) * 500482009405 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P07LogDown = q11EdgeS000G025082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P07LogH0 : Rat := ((97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316 : Rat) / 97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875)
def q11EdgeS000G025082P07LogH1 : Rat := ((130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569 : Rat) / 389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875)
def q11EdgeS000G025082P07LogH2 : Rat := ((313339533313929138811063778197815573992421114231836735565888643858596896 : Rat) / 1555843890729809099279897980268162276459349751588860918831316979075296875)
def q11EdgeS000G025082P07LogH3 : Rat := ((894084676778078564287300417342195841412219589289 : Rat) / 6211393989186591575762181158314970322758331361875)
def q11EdgeS000G025082P07LogH4 : Rat := ((2777155829392791791069876 : Rat) / 24797741932068584336948475)
def q11EdgeS000G025082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P07LogP1 : Rat := ((2427907808228910897289 : Rat) / 250482241738066508454025)
def q11EdgeS000G025082P07LogP2 : Rat := ((5894736325258913973780898463921655107549521 : Rat) / 62741353426127187633961425841565356795538700625)
def q11EdgeS000G025082P07LogP3 : Rat := ((14311876351546714240040031214794438823167469647027118650112148569 : Rat) / 15715594855856657568483817982506689661205553046352130493245626051265625)
def q11EdgeS000G025082P07LogP4 : Rat := ((34747916344326964837659755978650380410404794530318628036366355427844565121409467329441 : Rat) / 3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625)
def q11EdgeS000G025082P07LogP5 : Rat := ((84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449 : Rat) / 986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625)
def q11EdgeS000G025082P07LogP6 : Rat := ((204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761 : Rat) / 246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625)
theorem q11EdgeS000G025082P07LogH6_exact : hsum (q11EdgeS000G025082P07LogY ^ 2) 6 0 = q11EdgeS000G025082P07LogH6 := by
  have hBridge1 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt2 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge6 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge8 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P07LogH5_exact : hsum (q11EdgeS000G025082P07LogY ^ 2) 5 1 = q11EdgeS000G025082P07LogH5 := by
  have hBridge1 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt2 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge6 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge8 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427907808228910897289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250482241738066508454025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH6)) = q11EdgeS000G025082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 5 0 q11EdgeS000G025082P07LogH6 q11EdgeS000G025082P07LogH5 q11EdgeS000G025082P07LogH6_exact hBridge32
theorem q11EdgeS000G025082P07LogH4_exact : hsum (q11EdgeS000G025082P07LogY ^ 2) 4 2 = q11EdgeS000G025082P07LogH4 := by
  have hBridge1 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt2 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge6 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge8 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogH4 = N3.frac (2777155829392791791069876) (24797741932068584336948475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2755304659118731592994275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427907808228910897289 : Int) * (1 : Int) * (2755304659118731592994275 : Int) = (2427907808228910897289 : Int) * 250482241738066508454025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH5) = N3.frac (2427907808228910897289) (2755304659118731592994275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2755304659118731592994275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24797741932068584336948475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2755304659118731592994275 + (2427907808228910897289 : Int) * 9) * (24797741932068584336948475 : Int) = (2777155829392791791069876 : Int) * 9 * 2755304659118731592994275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH5)) = N3.frac (2777155829392791791069876) (24797741932068584336948475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24797741932068584336948475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24797741932068584336948475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2777155829392791791069876 : Int) * 24797741932068584336948475 = (2777155829392791791069876 : Int) * 24797741932068584336948475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH5)) = q11EdgeS000G025082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 4 1 q11EdgeS000G025082P07LogH5 q11EdgeS000G025082P07LogH4 q11EdgeS000G025082P07LogH5_exact hBridge32
theorem q11EdgeS000G025082P07LogH3_exact : hsum (q11EdgeS000G025082P07LogY ^ 2) 3 3 = q11EdgeS000G025082P07LogH3 := by
  have hBridge1 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt2 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge6 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge8 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogH3 = N3.frac (894084676778078564287300417342195841412219589289) (6211393989186591575762181158314970322758331361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P07LogH4 = N3.frac (2777155829392791791069876) (24797741932068584336948475) := rfl
  have hInt19 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24797741932068584336948475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6211393989186591575762181158314970322758331361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427907808228910897289 : Int) * (2777155829392791791069876 : Int) * (6211393989186591575762181158314970322758331361875 : Int) = (6742678322851196321274537582914366732457966164 : Int) * 250482241738066508454025 * 24797741932068584336948475 := rfl
  have hBridge23 : ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH4) = N3.frac (6742678322851196321274537582914366732457966164) (6211393989186591575762181158314970322758331361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6211393989186591575762181158314970322758331361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6211393989186591575762181158314970322758331361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6211393989186591575762181158314970322758331361875 + (6742678322851196321274537582914366732457966164 : Int) * 7) * (6211393989186591575762181158314970322758331361875 : Int) = (894084676778078564287300417342195841412219589289 : Int) * 7 * 6211393989186591575762181158314970322758331361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH4)) = N3.frac (894084676778078564287300417342195841412219589289) (6211393989186591575762181158314970322758331361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6211393989186591575762181158314970322758331361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6211393989186591575762181158314970322758331361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (894084676778078564287300417342195841412219589289 : Int) * 6211393989186591575762181158314970322758331361875 = (894084676778078564287300417342195841412219589289 : Int) * 6211393989186591575762181158314970322758331361875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH4)) = q11EdgeS000G025082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 3 2 q11EdgeS000G025082P07LogH4 q11EdgeS000G025082P07LogH3 q11EdgeS000G025082P07LogH4_exact hBridge32
theorem q11EdgeS000G025082P07LogH2_exact : hsum (q11EdgeS000G025082P07LogY ^ 2) 2 4 = q11EdgeS000G025082P07LogH2 := by
  have hBridge1 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt2 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge6 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge8 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogH2 = N3.frac (313339533313929138811063778197815573992421114231836735565888643858596896) (1555843890729809099279897980268162276459349751588860918831316979075296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P07LogH3 = N3.frac (894084676778078564287300417342195841412219589289) (6211393989186591575762181158314970322758331361875) := rfl
  have hInt19 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6211393989186591575762181158314970322758331361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427907808228910897289 : Int) * (894084676778078564287300417342195841412219589289 : Int) * (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) = (2170755167967318955084182144183118700551163914064551799625248043537521 : Int) * 250482241738066508454025 * 6211393989186591575762181158314970322758331361875 := rfl
  have hBridge23 : ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH3) = N3.frac (2170755167967318955084182144183118700551163914064551799625248043537521) (1555843890729809099279897980268162276459349751588860918831316979075296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1555843890729809099279897980268162276459349751588860918831316979075296875 + (2170755167967318955084182144183118700551163914064551799625248043537521 : Int) * 5) * (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) = (313339533313929138811063778197815573992421114231836735565888643858596896 : Int) * 5 * 1555843890729809099279897980268162276459349751588860918831316979075296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH3)) = N3.frac (313339533313929138811063778197815573992421114231836735565888643858596896) (1555843890729809099279897980268162276459349751588860918831316979075296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (313339533313929138811063778197815573992421114231836735565888643858596896 : Int) * 1555843890729809099279897980268162276459349751588860918831316979075296875 = (313339533313929138811063778197815573992421114231836735565888643858596896 : Int) * 1555843890729809099279897980268162276459349751588860918831316979075296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH3)) = q11EdgeS000G025082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 2 3 q11EdgeS000G025082P07LogH3 q11EdgeS000G025082P07LogH2 q11EdgeS000G025082P07LogH3_exact hBridge32
theorem q11EdgeS000G025082P07LogH1_exact : hsum (q11EdgeS000G025082P07LogY ^ 2) 1 5 = q11EdgeS000G025082P07LogH1 := by
  have hBridge1 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt2 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge6 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge8 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogH1 = N3.frac (130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569) (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P07LogH2 = N3.frac (313339533313929138811063778197815573992421114231836735565888643858596896) (1555843890729809099279897980268162276459349751588860918831316979075296875) := rfl
  have hInt19 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1555843890729809099279897980268162276459349751588860918831316979075296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427907808228910897289 : Int) * (313339533313929138811063778197815573992421114231836735565888643858596896 : Int) * (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) = (760759499559691505005105610759860244748069394449880021806011251991758840369290742699910214944 : Int) * 250482241738066508454025 * 1555843890729809099279897980268162276459349751588860918831316979075296875 := rfl
  have hBridge23 : ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH2) = N3.frac (760759499559691505005105610759860244748069394449880021806011251991758840369290742699910214944) (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 + (760759499559691505005105610759860244748069394449880021806011251991758840369290742699910214944 : Int) * 3) * (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) = (130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569 : Int) * 3 * 389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH2)) = N3.frac (130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569) (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569 : Int) * 389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 = (130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569 : Int) * 389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH2)) = q11EdgeS000G025082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 1 4 q11EdgeS000G025082P07LogH2 q11EdgeS000G025082P07LogH1 q11EdgeS000G025082P07LogH2_exact hBridge32
theorem q11EdgeS000G025082P07LogH0_exact : hsum (q11EdgeS000G025082P07LogY ^ 2) 0 6 = q11EdgeS000G025082P07LogH0 := by
  have hBridge1 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt2 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge6 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge8 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P07LogH0 = N3.frac (97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316) (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P07LogH1 = N3.frac (130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569) (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875) := rfl
  have hInt19 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427907808228910897289 : Int) * (130664514681052350445103815027321280628924931606352028775639904226913295990335624082441298105569 : Int) * (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) = (317241395452568162601891235062592263398187188491779853402449802707932273615687700698264236953140018241767735637902441 : Int) * 250482241738066508454025 * 389711265544477976820296128249684261152530586635706446261501678924764611449899000019224163671875 := rfl
  have hBridge23 : ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH1) = N3.frac (317241395452568162601891235062592263398187188491779853402449802707932273615687700698264236953140018241767735637902441) (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 + (317241395452568162601891235062592263398187188491779853402449802707932273615687700698264236953140018241767735637902441 : Int) * 1) * (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) = (97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316 : Int) * 1 * 97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH1)) = N3.frac (97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316) (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316 : Int) * 97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 = (97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316 : Int) * 97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P07LogY ^ 2) * q11EdgeS000G025082P07LogH1)) = q11EdgeS000G025082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 0 5 q11EdgeS000G025082P07LogH1 q11EdgeS000G025082P07LogH0 q11EdgeS000G025082P07LogH1_exact hBridge32
theorem q11EdgeS000G025082P07LogP0_exact : (q11EdgeS000G025082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P07LogP0 := by
  have hBridge1 : q11EdgeS000G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P07LogP1_exact : (q11EdgeS000G025082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P07LogP1 := by
  have hBridge1 : q11EdgeS000G025082P07LogP1 = N3.frac (2427907808228910897289) (250482241738066508454025) := rfl
  have hBridge2 : q11EdgeS000G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt4 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge8 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge10 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2427907808228910897289 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 1 * 250482241738066508454025 := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogP0 * (q11EdgeS000G025082P07LogY ^ 2)) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2427907808228910897289 : Int) * 250482241738066508454025 = (2427907808228910897289 : Int) * 250482241738066508454025 := rfl
  have hBridge19 : (q11EdgeS000G025082P07LogP0 * (q11EdgeS000G025082P07LogY ^ 2)) = q11EdgeS000G025082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 0 q11EdgeS000G025082P07LogP0 q11EdgeS000G025082P07LogP1 q11EdgeS000G025082P07LogP0_exact hBridge19
theorem q11EdgeS000G025082P07LogP2_exact : (q11EdgeS000G025082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P07LogP2 := by
  have hBridge1 : q11EdgeS000G025082P07LogP2 = N3.frac (5894736325258913973780898463921655107549521) (62741353426127187633961425841565356795538700625) := rfl
  have hBridge2 : q11EdgeS000G025082P07LogP1 = N3.frac (2427907808228910897289) (250482241738066508454025) := rfl
  have hBridge3 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt4 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge8 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge10 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge9.trans hBridge8
  have hInt11 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62741353426127187633961425841565356795538700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2427907808228910897289 : Int) * (2427907808228910897289 : Int) * (62741353426127187633961425841565356795538700625 : Int) = (5894736325258913973780898463921655107549521 : Int) * 250482241738066508454025 * 250482241738066508454025 := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogP1 * (q11EdgeS000G025082P07LogY ^ 2)) = N3.frac (5894736325258913973780898463921655107549521) (62741353426127187633961425841565356795538700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62741353426127187633961425841565356795538700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62741353426127187633961425841565356795538700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5894736325258913973780898463921655107549521 : Int) * 62741353426127187633961425841565356795538700625 = (5894736325258913973780898463921655107549521 : Int) * 62741353426127187633961425841565356795538700625 := rfl
  have hBridge19 : (q11EdgeS000G025082P07LogP1 * (q11EdgeS000G025082P07LogY ^ 2)) = q11EdgeS000G025082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 1 q11EdgeS000G025082P07LogP1 q11EdgeS000G025082P07LogP2 q11EdgeS000G025082P07LogP1_exact hBridge19
theorem q11EdgeS000G025082P07LogP3_exact : (q11EdgeS000G025082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P07LogP3 := by
  have hBridge1 : q11EdgeS000G025082P07LogP3 = N3.frac (14311876351546714240040031214794438823167469647027118650112148569) (15715594855856657568483817982506689661205553046352130493245626051265625) := rfl
  have hBridge2 : q11EdgeS000G025082P07LogP2 = N3.frac (5894736325258913973780898463921655107549521) (62741353426127187633961425841565356795538700625) := rfl
  have hBridge3 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt4 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge8 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge10 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge9.trans hBridge8
  have hInt11 : (62741353426127187633961425841565356795538700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15715594855856657568483817982506689661205553046352130493245626051265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5894736325258913973780898463921655107549521 : Int) * (2427907808228910897289 : Int) * (15715594855856657568483817982506689661205553046352130493245626051265625 : Int) = (14311876351546714240040031214794438823167469647027118650112148569 : Int) * 62741353426127187633961425841565356795538700625 * 250482241738066508454025 := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogP2 * (q11EdgeS000G025082P07LogY ^ 2)) = N3.frac (14311876351546714240040031214794438823167469647027118650112148569) (15715594855856657568483817982506689661205553046352130493245626051265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15715594855856657568483817982506689661205553046352130493245626051265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15715594855856657568483817982506689661205553046352130493245626051265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14311876351546714240040031214794438823167469647027118650112148569 : Int) * 15715594855856657568483817982506689661205553046352130493245626051265625 = (14311876351546714240040031214794438823167469647027118650112148569 : Int) * 15715594855856657568483817982506689661205553046352130493245626051265625 := rfl
  have hBridge19 : (q11EdgeS000G025082P07LogP2 * (q11EdgeS000G025082P07LogY ^ 2)) = q11EdgeS000G025082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 2 q11EdgeS000G025082P07LogP2 q11EdgeS000G025082P07LogP3 q11EdgeS000G025082P07LogP2_exact hBridge19
theorem q11EdgeS000G025082P07LogP4_exact : (q11EdgeS000G025082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P07LogP4 := by
  have hBridge1 : q11EdgeS000G025082P07LogP4 = N3.frac (34747916344326964837659755978650380410404794530318628036366355427844565121409467329441) (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625) := rfl
  have hBridge2 : q11EdgeS000G025082P07LogP3 = N3.frac (14311876351546714240040031214794438823167469647027118650112148569) (15715594855856657568483817982506689661205553046352130493245626051265625) := rfl
  have hBridge3 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt4 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge8 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge10 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge9.trans hBridge8
  have hInt11 : (15715594855856657568483817982506689661205553046352130493245626051265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14311876351546714240040031214794438823167469647027118650112148569 : Int) * (2427907808228910897289 : Int) * (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 : Int) = (34747916344326964837659755978650380410404794530318628036366355427844565121409467329441 : Int) * 15715594855856657568483817982506689661205553046352130493245626051265625 * 250482241738066508454025 := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogP3 * (q11EdgeS000G025082P07LogY ^ 2)) = N3.frac (34747916344326964837659755978650380410404794530318628036366355427844565121409467329441) (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34747916344326964837659755978650380410404794530318628036366355427844565121409467329441 : Int) * 3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 = (34747916344326964837659755978650380410404794530318628036366355427844565121409467329441 : Int) * 3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 := rfl
  have hBridge19 : (q11EdgeS000G025082P07LogP3 * (q11EdgeS000G025082P07LogY ^ 2)) = q11EdgeS000G025082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 3 q11EdgeS000G025082P07LogP3 q11EdgeS000G025082P07LogP4 q11EdgeS000G025082P07LogP3_exact hBridge19
theorem q11EdgeS000G025082P07LogP5_exact : (q11EdgeS000G025082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P07LogP5 := by
  have hBridge1 : q11EdgeS000G025082P07LogP5 = N3.frac (84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449) (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625) := rfl
  have hBridge2 : q11EdgeS000G025082P07LogP4 = N3.frac (34747916344326964837659755978650380410404794530318628036366355427844565121409467329441) (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625) := rfl
  have hBridge3 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt4 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge8 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge10 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge9.trans hBridge8
  have hInt11 : (3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34747916344326964837659755978650380410404794530318628036366355427844565121409467329441 : Int) * (2427907808228910897289 : Int) * (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 : Int) = (84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449 : Int) * 3936477429742201786063597255047315769217480673087943901631330090149137489392919192113375390625 * 250482241738066508454025 := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogP4 * (q11EdgeS000G025082P07LogY ^ 2)) = N3.frac (84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449) (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449 : Int) * 986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 = (84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449 : Int) * 986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 := rfl
  have hBridge19 : (q11EdgeS000G025082P07LogP4 * (q11EdgeS000G025082P07LogY ^ 2)) = q11EdgeS000G025082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 4 q11EdgeS000G025082P07LogP4 q11EdgeS000G025082P07LogP5 q11EdgeS000G025082P07LogP4_exact hBridge19
theorem q11EdgeS000G025082P07LogP6_exact : (q11EdgeS000G025082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P07LogP6 := by
  have hBridge1 : q11EdgeS000G025082P07LogP6 = N3.frac (204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761) (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625) := rfl
  have hBridge2 : q11EdgeS000G025082P07LogP5 = N3.frac (84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449) (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625) := rfl
  have hBridge3 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hInt4 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge8 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge10 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge9.trans hBridge8
  have hInt11 : (986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84364737412076431143598568193726586860549685987763239324984498750643054812753108591434546566089869876785449 : Int) * (2427907808228910897289 : Int) * (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 : Int) = (204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761 : Int) * 986017691153128907825313786475725672776915843651793973625374111766973015530115878960548850588920641476004949228515625 * 250482241738066508454025 := rfl
  have hBridge15 : (q11EdgeS000G025082P07LogP5 * (q11EdgeS000G025082P07LogY ^ 2)) = N3.frac (204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761) (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761 : Int) * 246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 = (204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761 : Int) * 246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 := rfl
  have hBridge19 : (q11EdgeS000G025082P07LogP5 * (q11EdgeS000G025082P07LogY ^ 2)) = q11EdgeS000G025082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07LogY ^ 2) 5 q11EdgeS000G025082P07LogP5 q11EdgeS000G025082P07LogP6 q11EdgeS000G025082P07LogP5_exact hBridge19
def q11EdgeS000G025082P07LogPositive : QI := ⟨((544920008207 : Rat) / 1099511627776), ((544920008209 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P07LogPositive_exact : logPos q11EdgeS000G025082P07LogArgument q11EdgeS000G025082P07LogK = q11EdgeS000G025082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P07LogArgument q11EdgeS000G025082P07LogK q11EdgeS000G025082P07LogDown q11EdgeS000G025082P07LogUp q11EdgeS000G025082P07LogY q11EdgeS000G025082P07LogH0 q11EdgeS000G025082P07LogP6 q11EdgeS000G025082P07LogPositive
    q11EdgeS000G025082P07LogDown_exact q11EdgeS000G025082P07LogUp_exact q11EdgeS000G025082P07LogY_exact q11EdgeS000G025082P07LogH0_exact q11EdgeS000G025082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P07LogDown = N3.frac (225604102461) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G025082P07LogUp = N3.frac (902416409845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082P07LogY = N3.frac (-49273804483) (500482009405) := rfl
  have hBridge7 : q11EdgeS000G025082P07LogH0 = N3.frac (97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316) (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875) := rfl
  have hBridge8 : q11EdgeS000G025082P07LogP6 = N3.frac (204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761) (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225604102461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225604102460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500482009405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500482009404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49273804483 : Int) * 1 < (0 : Int) * 500482009405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49273804482 rfl
  have hBridge16 : q11EdgeS000G025082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082P07LogY) = N3.frac (49273804483) (500482009405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49273804483) (500482009405))
  have hInt18 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49273804483 : Int) * (97932992819612330037307956096159433868312855710019383242314486867638260811097159717792600445256283524366257709260949316 : Int) * (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 : Int) = (-4825531140628620838114380324342507891623216021330885234022050638314478763176162444651136050683696859206837148848515475023556583628 : Int) * 500482009405 * 97615751424159761874706064861096841604914668521527603388912037064930328537481472017094336208303143506124489973623046875 := rfl
  have hBridge22 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0) = N3.frac (-4825531140628620838114380324342507891623216021330885234022050638314478763176162444651136050683696859206837148848515475023556583628) (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4825531140628620838114380324342507891623216021330885234022050638314478763176162444651136050683696859206837148848515475023556583628 : Int) * (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 : Int) = (-9651062281257241676228760648685015783246432042661770468044101276628957526352324889302272101367393718413674297697030950047113167256 : Int) * 1 * 48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) = N3.frac (-9651062281257241676228760648685015783246432042661770468044101276628957526352324889302272101367393718413674297697030950047113167256) (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123609007481806874537732842967562907668557984276342979046064000605305976601654150253721946544114384910027784921945905553681021871393864825561085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49273804483 : Int) * (204829804701962088406866616532899209509560398760622387347728587383623970085880851468359141496838520057707875421594001001528747761 : Int) * (123609007481806874537732842967562907668557984276342979046064000605305976601654150253721946544114384910027784921945905553681021871393864825561085205078125 : Int) = (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563 : Int) * 500482009405 * 246979921673428237577256062262917831382179139563357266500471363941905600457223192749265345681310833910708860641799447767466593440664306640625 := rfl
  have hBridge32 : ((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) = N3.frac (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563) (123609007481806874537732842967562907668557984276342979046064000605305976601654150253721946544114384910027784921945905553681021871393864825561085205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500482009405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49273804483 : Int) * (-49273804483 : Int) * (250482241738066508454025 : Int) = (2427907808228910897289 : Int) * 500482009405 * 500482009405 := rfl
  have hBridge37 : (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) = N3.frac (2427907808228910897289) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082P07LogY ^ 2) = (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogY) := pow_two q11EdgeS000G025082P07LogY
  have hBridge39 : (q11EdgeS000G025082P07LogY ^ 2) = N3.frac (2427907808228910897289) (250482241738066508454025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250482241738066508454025 - (2427907808228910897289 : Int) * 1) * (250482241738066508454025 : Int) = (248054333929837597556736 : Int) * 1 * 250482241738066508454025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2)) = N3.frac (248054333929837597556736) (250482241738066508454025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (123609007481806874537732842967562907668557984276342979046064000605305976601654150253721946544114384910027784921945905553681021871393864825561085205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250482241738066508454025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (122410873544845642040852358235014937921928367086190246730885492871799080783266962145433689523270494217924031175838309271580298078241506407219200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (248054333929837597556736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563 : Int) * 250482241738066508454025 * (122410873544845642040852358235014937921928367086190246730885492871799080783266962145433689523270494217924031175838309271580298078241506407219200000000000 : Int) = (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563 : Int) * 123609007481806874537732842967562907668557984276342979046064000605305976601654150253721946544114384910027784921945905553681021871393864825561085205078125 * (248054333929837597556736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))) = N3.frac (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563) (122410873544845642040852358235014937921928367086190246730885492871799080783266962145433689523270494217924031175838309271580298078241506407219200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (122410873544845642040852358235014937921928367086190246730885492871799080783266962145433689523270494217924031175838309271580298078241506407219200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563 : Int) * (61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 : Int) = (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563 : Int) * 1 * 122410873544845642040852358235014937921928367086190246730885492871799080783266962145433689523270494217924031175838309271580298078241506407219200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2)))) = N3.frac (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563) (61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G025082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G025082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G025082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902416409845 : Int) * 274877906944 - (225604102461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G025082P07LogUp - q11EdgeS000G025082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902416409844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225604102461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (902416409844 : Int) = (1 : Int) * 1099511627776 * (225604102461 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082P07LogUp - q11EdgeS000G025082P07LogDown) / q11EdgeS000G025082P07LogDown) = N3.frac (1) (902416409844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (403955882697990618734812782175549295142363611384427814211922126476936966584780975079931175426792630919149302880266420596214983658196971143823360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9651062281257241676228760648685015783246432042661770468044101276628957526352324889302272101367393718413674297697030950047113167256 : Int) * 61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 - (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563 : Int) * 48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375) * (403955882697990618734812782175549295142363611384427814211922126476936966584780975079931175426792630919149302880266420596214983658196971143823360000000000 : Int) = (-79799594196488080471790982903836994254543426928495334084614384866477540566467969378218265606794327036395721821253757990766250820686712805155367634797463 : Int) * 48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 * 61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) = N3.frac (-79799594196488080471790982903836994254543426928495334084614384866477540566467969378218265606794327036395721821253757990766250820686712805155367634797463) (403955882697990618734812782175549295142363611384427814211922126476936966584780975079931175426792630919149302880266420596214983658196971143823360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (403955882697990618734812782175549295142363611384427814211922126476936966584780975079931175426792630919149302880266420596214983658196971143823360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-79799594196488080471790982903836994254543426928495334084614384866477540566467969378218265606794327036395721821253757990766250820686712805155367634797463 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 403955882697990618734812782175549295142363611384427814211922126476936966584780975079931175426792630919149302880266420596214983658196971143823360000000000) * (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 : Int) = (9775453465147856948185711848668324463341219790901550229068278107666522362302942982656585746517544426826822862357779619428941111322327259339251481581432066581669 : Int) * 403955882697990618734812782175549295142363611384427814211922126476936966584780975079931175426792630919149302880266420596214983658196971143823360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) + ((q11EdgeS000G025082P07LogK : Rat) * L2.lo)) = N3.frac (9775453465147856948185711848668324463341219790901550229068278107666522362302942982656585746517544426826822862357779619428941111322327259339251481581432066581669) (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9651062281257241676228760648685015783246432042661770468044101276628957526352324889302272101367393718413674297697030950047113167256 : Int) * 61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 + (10092743749175554030638306617701810986519333407810423033564671348890468018003933794085491798940953199946571730652944001555033701279338012563 : Int) * 48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375) * (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 : Int) = (-398997970981774281271509327953162843035948815117366394418156436412172434523313076001903068403561992723248506195072316219608159799330931801492401865158157 : Int) * 48854927422342468086799201185422009498726698425213635444256584007048169282765541973072651894976205907323261666079637948018505859375 * 61205436772422821020426179117507468960964183543095123365442746435899540391633481072716844761635247108962015587919154635790149039120753203609600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) = N3.frac (-398997970981774281271509327953162843035948815117366394418156436412172434523313076001903068403561992723248506195072316219608159799330931801492401865158157) (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902416409844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-398997970981774281271509327953162843035948815117366394418156436412172434523313076001903068403561992723248506195072316219608159799330931801492401865158157 : Int) * 902416409844 + (1 : Int) * 2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000) * (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 : Int) = (-398997970979536091239216906831619096279572154181306314168787398907678050956988291782530804091987994296358743730324418451545626279136158141025201865158157 : Int) * 2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 * 902416409844 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) + ((q11EdgeS000G025082P07LogUp - q11EdgeS000G025082P07LogDown) / q11EdgeS000G025082P07LogDown)) = N3.frac (-398997970979536091239216906831619096279572154181306314168787398907678050956988291782530804091987994296358743730324418451545626279136158141025201865158157) (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-398997970979536091239216906831619096279572154181306314168787398907678050956988291782530804091987994296358743730324418451545626279136158141025201865158157 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000) * (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 : Int) = (9775453465176219361484127738327072784501562021097332482290898649479332820763989523095503800960000928399279124594872731312548282598682122500703739658777211657051 : Int) * 2019779413489953093674063910877746475711818056922139071059610632384684832923904875399655877133963154595746514401332102981074918290984855719116800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) + ((q11EdgeS000G025082P07LogUp - q11EdgeS000G025082P07LogDown) / q11EdgeS000G025082P07LogDown)) + ((q11EdgeS000G025082P07LogK : Rat) * L2.hi)) = N3.frac (9775453465176219361484127738327072784501562021097332482290898649479332820763989523095503800960000928399279124594872731312548282598682122500703739658777211657051) (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544920008207 : Int) * 19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 ≤ (9775453465147856948185711848668324463341219790901550229068278107666522362302942982656585746517544426826822862357779619428941111322327259339251481581432066581669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1591065929031438556004626992368968408983286750875809930815417849756349235240840209879049981684658368305143528635867725568996144948412469196054224374494232838144 rfl
  have hInt115 : (9775453465147856948185711848668324463341219790901550229068278107666522362302942982656585746517544426826822862357779619428941111322327259339251481581432066581669 : Int) * 1099511627776 < ((544920008207 : Int)+1) * 19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18133342405831384624406153387296524517889936461254454435001092232125338586281668338945714443451700563293943526064641092605563603986986512435945775625505767161855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) + ((q11EdgeS000G025082P07LogK : Rat) * L2.lo))) = N3.frac (544920008207) 1099511627776 := root129_rdn_cert (544920008207 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544920008209 : Int)-1) * 19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 < (9775453465176219361484127738327072784501562021097332482290898649479332820763989523095503800960000928399279124594872731312548282598682122500703739658777211657051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13051460807565539456507418370418586101908707949202079197977204839736774980206531201354621724553987935577023167557569248006203530475123262296658794778627277848575 rfl
  have hInt119 : (9775453465176219361484127738327072784501562021097332482290898649479332820763989523095503800960000928399279124594872731312548282598682122500703739658777211657051 : Int) * 1099511627776 ≤ (544920008209 : Int) * 19724408334862823180410780379665492926873223212130264365816510081881687821522508548824764425136358931599087054700508818174559748935398981632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6672947527297283723903362009246906824964515262928185167839305242144912841315977347470142700582370996022063887142939570168356218460275719335341205221372722151424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) + ((q11EdgeS000G025082P07LogUp - q11EdgeS000G025082P07LogDown) / q11EdgeS000G025082P07LogDown)) + ((q11EdgeS000G025082P07LogK : Rat) * L2.hi))) = N3.frac (544920008209) 1099511627776 := root129_rup_cert (544920008209 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082P07LogPositive.lo = N3.frac (544920008207) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G025082P07LogPositive.hi = N3.frac (544920008209) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544920008207 : Int) * 1099511627776 = (544920008207 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) + ((q11EdgeS000G025082P07LogK : Rat) * L2.lo))) = q11EdgeS000G025082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544920008209 : Int) * 1099511627776 = (544920008209 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082P07LogY * q11EdgeS000G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P07LogY) * q11EdgeS000G025082P07LogP6) / ((1 : Rat) - (q11EdgeS000G025082P07LogY ^ 2))))) + ((q11EdgeS000G025082P07LogUp - q11EdgeS000G025082P07LogDown) / q11EdgeS000G025082P07LogDown)) + ((q11EdgeS000G025082P07LogK : Rat) * L2.hi))) = q11EdgeS000G025082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082P07LogValue : QI := ⟨((544920008207 : Rat) / 1099511627776), ((544920008209 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P07LogValue_exact : logI q11EdgeS000G025082P07LogArgument = q11EdgeS000G025082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P07LogArgument q11EdgeS000G025082P07LogK q11EdgeS000G025082P07LogPositive q11EdgeS000G025082P07LogValue q11EdgeS000G025082P07LogK_exact q11EdgeS000G025082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P07LogArgument = N3.frac (641696198278446737245012327860822401973209) (390923981329361995753892625892141406640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390923981329361995753892625892141406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390923981329361995753892625892141406640624 rfl
  have hInt7 : (0 : Int) * 390923981329361995753892625892141406640625 < (641696198278446737245012327860822401973209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641696198278446737245012327860822401973208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P07LogPositive.lo = N3.frac (544920008207) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082P07LogPositive.hi = N3.frac (544920008209) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082P07LogValue.lo = N3.frac (544920008207) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082P07LogValue.hi = N3.frac (544920008209) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544920008207 : Int) * 1099511627776 = (544920008207 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082P07LogPositive.lo = q11EdgeS000G025082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544920008209 : Int) * 1099511627776 = (544920008209 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082P07LogPositive.hi = q11EdgeS000G025082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P07AtanMagnitude : Rat := ((800570049547551522203 : Rat) / 27996322006250000000)
def q11EdgeS000G025082P07AtanReduced : Rat := ((27996322006250000000 : Rat) / 800570049547551522203)
def q11EdgeS000G025082P07AtanRatio : Rat := ((27996322006250000000 : Rat) / 800570049547551522203)
def q11EdgeS000G025082P07AtanDown : Rat := ((19225226823 : Rat) / 549755813888)
def q11EdgeS000G025082P07AtanUp : Rat := ((38450453647 : Rat) / 1099511627776)
def q11EdgeS000G025082P07AtanIndex : Nat := 0
theorem q11EdgeS000G025082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P07AtanArgument = q11EdgeS000G025082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P07AtanArgument = N3.frac (800570049547551522203) (27996322006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27996322006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27996322006249999999 rfl
  have hInt5 : (0 : Int) * 27996322006250000000 ≤ (800570049547551522203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800570049547551522203 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P07AtanMagnitude = N3.frac (800570049547551522203) (27996322006250000000) := rfl
  have hInt8 : (27996322006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27996322006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800570049547551522203 : Int) * 27996322006250000000 = (800570049547551522203 : Int) * 27996322006250000000 := rfl
  have hBridge11 : q11EdgeS000G025082P07AtanArgument = q11EdgeS000G025082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P07AtanMagnitude = q11EdgeS000G025082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P07AtanMagnitude = N3.frac (800570049547551522203) (27996322006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27996322006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27996322006249999999 rfl
  have hInt5 : (1 : Int) * 27996322006250000000 < (800570049547551522203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772573727541301522202 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27996322006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27996322006250000000 * (800570049547551522203 : Int) = (27996322006250000000 : Int) * 1 * (800570049547551522203 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P07AtanMagnitude) = N3.frac (27996322006250000000) (800570049547551522203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P07AtanReduced = N3.frac (27996322006250000000) (800570049547551522203) := rfl
  have hInt14 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27996322006250000000 : Int) * 800570049547551522203 = (27996322006250000000 : Int) * 800570049547551522203 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P07AtanMagnitude) = q11EdgeS000G025082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P07AtanIndex_exact : atIdx q11EdgeS000G025082P07AtanReduced = q11EdgeS000G025082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P07AtanReduced = N3.frac (27996322006250000000) (800570049547551522203) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800570049547551522203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800570049547551522202 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27996322006250000000 : Int) * 8 < (1 : Int) * 800570049547551522203 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576599473497551522202 rfl
  have hBridge13 : q11EdgeS000G025082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P07AtanIndex]
theorem q11EdgeS000G025082P07AtanRatio_exact : (q11EdgeS000G025082P07AtanReduced - (q11EdgeS000G025082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P07AtanReduced * ((q11EdgeS000G025082P07AtanIndex : Rat) / 4)) = q11EdgeS000G025082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P07AtanReduced = N3.frac (27996322006250000000) (800570049547551522203) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27996322006250000000 : Int) * 1 - (0 : Int) * 800570049547551522203) * (800570049547551522203 : Int) = (27996322006250000000 : Int) * 800570049547551522203 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P07AtanReduced - ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (27996322006250000000) (800570049547551522203) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27996322006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800570049547551522203 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P07AtanReduced * ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P07AtanReduced * ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27996322006250000000 : Int) * 1 * (800570049547551522203 : Int) = (27996322006250000000 : Int) * 800570049547551522203 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P07AtanReduced - ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P07AtanReduced * ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27996322006250000000) (800570049547551522203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P07AtanRatio = N3.frac (27996322006250000000) (800570049547551522203) := rfl
  have hInt35 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800570049547551522203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27996322006250000000 : Int) * 800570049547551522203 = (27996322006250000000 : Int) * 800570049547551522203 := rfl
  have hBridge38 : ((q11EdgeS000G025082P07AtanReduced - ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P07AtanReduced * ((q11EdgeS000G025082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P07AtanDown_exact : rdn q11EdgeS000G025082P07AtanRatio = q11EdgeS000G025082P07AtanDown := by
  have hBridge1 : q11EdgeS000G025082P07AtanRatio = N3.frac (27996322006250000000) (800570049547551522203) := rfl
  have hInt2 : 0 < (800570049547551522203 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38450453646 : Int) * 800570049547551522203 ≤ (27996322006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328934468336808697862 rfl
  have hInt4 : (27996322006250000000 : Int) * 1099511627776 < ((38450453646 : Int)+1) * 800570049547551522203 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471635581210742824340 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P07AtanRatio) = N3.frac (38450453646) 1099511627776 := root129_rdn_cert (38450453646 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38450453646 : Int) * 549755813888 = (19225226823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P07AtanRatio) = q11EdgeS000G025082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P07AtanUp_exact : rup q11EdgeS000G025082P07AtanRatio = q11EdgeS000G025082P07AtanUp := by
  have hBridge1 : q11EdgeS000G025082P07AtanRatio = N3.frac (27996322006250000000) (800570049547551522203) := rfl
  have hInt2 : 0 < (800570049547551522203 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38450453647 : Int)-1) * 800570049547551522203 < (27996322006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328934468336808697861 rfl
  have hInt4 : (27996322006250000000 : Int) * 1099511627776 ≤ (38450453647 : Int) * 800570049547551522203 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471635581210742824341 rfl
  have hBridge5 : (rup q11EdgeS000G025082P07AtanRatio) = N3.frac (38450453647) 1099511627776 := root129_rup_cert (38450453647 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P07AtanUp = N3.frac (38450453647) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38450453647 : Int) * 1099511627776 = (38450453647 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P07AtanRatio) = q11EdgeS000G025082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P07AtanH0 : Rat := ((88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543 : Rat) / (35 * 2 ^ 390))
def q11EdgeS000G025082P07AtanH1 : Rat := ((291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179 : Rat) / (105 * 2 ^ 312))
def q11EdgeS000G025082P07AtanH2 : Rat := ((193080250406761319986708899316589229473715722291095997630129028239041063 : Rat) / (35 * 2 ^ 234))
def q11EdgeS000G025082P07AtanH3 : Rat := ((91257055601547994281101001321313946327093822805 : Rat) / (7 * 2 ^ 156))
def q11EdgeS000G025082P07AtanH4 : Rat := ((301929047256606185671093 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G025082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P07AtanP1 : Rat := ((369609346395798673329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G025082P07AtanP2 : Rat := ((136611068943129493750255255476996455942241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G025082P07AtanP3 : Rat := ((50492727902501483228090140085718005098034668123959786451190289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G025082P07AtanP4 : Rat := ((18662584157784479696536633428263437557062208328834403829236192434368259399128102081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G025082P07AtanP5 : Rat := ((6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G025082P07AtanP6 : Rat := ((2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G025082P07AtanH6_exact : hsum (-q11EdgeS000G025082P07AtanDown ^ 2) 6 0 = q11EdgeS000G025082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge8 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (-369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P07AtanH5_exact : hsum (-q11EdgeS000G025082P07AtanDown ^ 2) 5 1 = q11EdgeS000G025082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge8 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (-369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-369609346395798673329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH6)) = q11EdgeS000G025082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P07AtanDown ^ 2) 5 0 q11EdgeS000G025082P07AtanH6 q11EdgeS000G025082P07AtanH5 q11EdgeS000G025082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aa5ea9d5581ee0b8 : q11EdgeS000G025082P07AtanH4 = N3.frac (301929047256606185671093) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanH4_exact : hsum (-q11EdgeS000G025082P07AtanDown ^ 2) 4 2 = q11EdgeS000G025082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge8 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (-369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P07AtanH4 = N3.frac (301929047256606185671093) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa5ea9d5581ee0b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-369609346395798673329 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-33600849672345333939 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH5) = N3.frac (-33600849672345333939) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-33600849672345333939 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301929047256606185671093 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH5)) = N3.frac (301929047256606185671093) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301929047256606185671093 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301929047256606185671093 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH5)) = q11EdgeS000G025082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P07AtanDown ^ 2) 4 1 q11EdgeS000G025082P07AtanH5 q11EdgeS000G025082P07AtanH4 q11EdgeS000G025082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6456b8d9fc24aa67 : q11EdgeS000G025082P07AtanH3 = N3.frac (91257055601547994281101001321313946327093822805) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanH3_exact : hsum (-q11EdgeS000G025082P07AtanDown ^ 2) 3 3 = q11EdgeS000G025082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge8 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (-369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P07AtanH3 = N3.frac (91257055601547994281101001321313946327093822805) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6456b8d9fc24aa67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P07AtanH4 = N3.frac (301929047256606185671093) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa5ea9d5581ee0b8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-369609346395798673329 : Int) * (301929047256606185671093 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-12399533090491158089900103350534628771708733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH4) = N3.frac (-12399533090491158089900103350534628771708733) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-12399533090491158089900103350534628771708733 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91257055601547994281101001321313946327093822805 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH4)) = N3.frac (91257055601547994281101001321313946327093822805) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91257055601547994281101001321313946327093822805 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91257055601547994281101001321313946327093822805 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH4)) = q11EdgeS000G025082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P07AtanDown ^ 2) 3 2 q11EdgeS000G025082P07AtanH4 q11EdgeS000G025082P07AtanH3 q11EdgeS000G025082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_509a0f65353aa303 : q11EdgeS000G025082P07AtanH2 = N3.frac (193080250406761319986708899316589229473715722291095997630129028239041063) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanH2_exact : hsum (-q11EdgeS000G025082P07AtanDown ^ 2) 2 4 = q11EdgeS000G025082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge8 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (-369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P07AtanH2 = N3.frac (193080250406761319986708899316589229473715722291095997630129028239041063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_509a0f65353aa303
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P07AtanH3 = N3.frac (91257055601547994281101001321313946327093822805) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6456b8d9fc24aa67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-369609346395798673329 : Int) * (91257055601547994281101001321313946327093822805 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-33729460674893212292852965433496638983065785934965182884330005467845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH3) = N3.frac (-33729460674893212292852965433496638983065785934965182884330005467845) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-33729460674893212292852965433496638983065785934965182884330005467845 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193080250406761319986708899316589229473715722291095997630129028239041063 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH3)) = N3.frac (193080250406761319986708899316589229473715722291095997630129028239041063) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193080250406761319986708899316589229473715722291095997630129028239041063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193080250406761319986708899316589229473715722291095997630129028239041063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH3)) = q11EdgeS000G025082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P07AtanDown ^ 2) 2 3 q11EdgeS000G025082P07AtanH3 q11EdgeS000G025082P07AtanH2 q11EdgeS000G025082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c18065ee4a83fcbe : q11EdgeS000G025082P07AtanH1 = N3.frac (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanH1_exact : hsum (-q11EdgeS000G025082P07AtanDown ^ 2) 1 5 = q11EdgeS000G025082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge8 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (-369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P07AtanH1 = N3.frac (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c18065ee4a83fcbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P07AtanH2 = N3.frac (193080250406761319986708899316589229473715722291095997630129028239041063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_509a0f65353aa303
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-369609346395798673329 : Int) * (193080250406761319986708899316589229473715722291095997630129028239041063 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-71364265154780192415411448031076626318847844092876641066194328234434296378679227818553908727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH2) = N3.frac (-71364265154780192415411448031076626318847844092876641066194328234434296378679227818553908727) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-71364265154780192415411448031076626318847844092876641066194328234434296378679227818553908727 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH2)) = N3.frac (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH2)) = q11EdgeS000G025082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P07AtanDown ^ 2) 1 4 q11EdgeS000G025082P07AtanH2 q11EdgeS000G025082P07AtanH1 q11EdgeS000G025082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1621a6c53422464a : q11EdgeS000G025082P07AtanH0 = N3.frac (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanH0_exact : hsum (-q11EdgeS000G025082P07AtanDown ^ 2) 0 6 = q11EdgeS000G025082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge8 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (-369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P07AtanH0 = N3.frac (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1621a6c53422464a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P07AtanH1 = N3.frac (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c18065ee4a83fcbe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-369609346395798673329 : Int) * (291815384771847584750198139546275223289381965383669990967998511834740800244935912514996186097179 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-35952564544587029053629750373478945839430726783697843264234340598165010245561372288704795986645373636564080823146297 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH1) = N3.frac (-35952564544587029053629750373478945839430726783697843264234340598165010245561372288704795986645373636564080823146297) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-35952564544587029053629750373478945839430726783697843264234340598165010245561372288704795986645373636564080823146297 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH1)) = N3.frac (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P07AtanDown ^ 2)) * q11EdgeS000G025082P07AtanH1)) = q11EdgeS000G025082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P07AtanDown ^ 2) 0 5 q11EdgeS000G025082P07AtanH1 q11EdgeS000G025082P07AtanH0 q11EdgeS000G025082P07AtanH1_exact hBridge33
theorem q11EdgeS000G025082P07AtanP0_exact : (q11EdgeS000G025082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e3baf1b12e80f43 : q11EdgeS000G025082P07AtanP1 = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanP1_exact : (q11EdgeS000G025082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P07AtanP1 = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e3baf1b12e80f43
  have hBridge2 : q11EdgeS000G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge10 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (369609346395798673329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07AtanP0 * (q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369609346395798673329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (369609346395798673329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P07AtanP0 * (q11EdgeS000G025082P07AtanDown ^ 2)) = q11EdgeS000G025082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07AtanDown ^ 2) 0 q11EdgeS000G025082P07AtanP0 q11EdgeS000G025082P07AtanP1 q11EdgeS000G025082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24c66e7a6cc67653 : q11EdgeS000G025082P07AtanP2 = N3.frac (136611068943129493750255255476996455942241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanP2_exact : (q11EdgeS000G025082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P07AtanP2 = N3.frac (136611068943129493750255255476996455942241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24c66e7a6cc67653
  have hBridge2 : q11EdgeS000G025082P07AtanP1 = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e3baf1b12e80f43
  have hBridge3 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge10 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (369609346395798673329 : Int) * (369609346395798673329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (136611068943129493750255255476996455942241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07AtanP1 * (q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (136611068943129493750255255476996455942241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136611068943129493750255255476996455942241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (136611068943129493750255255476996455942241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P07AtanP1 * (q11EdgeS000G025082P07AtanDown ^ 2)) = q11EdgeS000G025082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07AtanDown ^ 2) 1 q11EdgeS000G025082P07AtanP1 q11EdgeS000G025082P07AtanP2 q11EdgeS000G025082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_45022a9737d313ad : q11EdgeS000G025082P07AtanP3 = N3.frac (50492727902501483228090140085718005098034668123959786451190289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanP3_exact : (q11EdgeS000G025082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P07AtanP3 = N3.frac (50492727902501483228090140085718005098034668123959786451190289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_45022a9737d313ad
  have hBridge2 : q11EdgeS000G025082P07AtanP2 = N3.frac (136611068943129493750255255476996455942241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24c66e7a6cc67653
  have hBridge3 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge10 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136611068943129493750255255476996455942241 : Int) * (369609346395798673329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (50492727902501483228090140085718005098034668123959786451190289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07AtanP2 * (q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (50492727902501483228090140085718005098034668123959786451190289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50492727902501483228090140085718005098034668123959786451190289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (50492727902501483228090140085718005098034668123959786451190289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P07AtanP2 * (q11EdgeS000G025082P07AtanDown ^ 2)) = q11EdgeS000G025082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07AtanDown ^ 2) 2 q11EdgeS000G025082P07AtanP2 q11EdgeS000G025082P07AtanP3 q11EdgeS000G025082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f392ff0f1326e24e : q11EdgeS000G025082P07AtanP4 = N3.frac (18662584157784479696536633428263437557062208328834403829236192434368259399128102081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanP4_exact : (q11EdgeS000G025082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P07AtanP4 = N3.frac (18662584157784479696536633428263437557062208328834403829236192434368259399128102081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f392ff0f1326e24e
  have hBridge2 : q11EdgeS000G025082P07AtanP3 = N3.frac (50492727902501483228090140085718005098034668123959786451190289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_45022a9737d313ad
  have hBridge3 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge10 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50492727902501483228090140085718005098034668123959786451190289 : Int) * (369609346395798673329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (18662584157784479696536633428263437557062208328834403829236192434368259399128102081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07AtanP3 * (q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (18662584157784479696536633428263437557062208328834403829236192434368259399128102081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18662584157784479696536633428263437557062208328834403829236192434368259399128102081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (18662584157784479696536633428263437557062208328834403829236192434368259399128102081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P07AtanP3 * (q11EdgeS000G025082P07AtanDown ^ 2)) = q11EdgeS000G025082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07AtanDown ^ 2) 3 q11EdgeS000G025082P07AtanP3 q11EdgeS000G025082P07AtanP4 q11EdgeS000G025082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aadd09e1addd3e11 : q11EdgeS000G025082P07AtanP5 = N3.frac (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanP5_exact : (q11EdgeS000G025082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P07AtanP5 = N3.frac (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aadd09e1addd3e11
  have hBridge2 : q11EdgeS000G025082P07AtanP4 = N3.frac (18662584157784479696536633428263437557062208328834403829236192434368259399128102081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f392ff0f1326e24e
  have hBridge3 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge10 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18662584157784479696536633428263437557062208328834403829236192434368259399128102081 : Int) * (369609346395798673329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07AtanP4 * (q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P07AtanP4 * (q11EdgeS000G025082P07AtanDown ^ 2)) = q11EdgeS000G025082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07AtanDown ^ 2) 4 q11EdgeS000G025082P07AtanP4 q11EdgeS000G025082P07AtanP5 q11EdgeS000G025082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af0d7aae9481da9e : q11EdgeS000G025082P07AtanP6 = N3.frac (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanP6_exact : (q11EdgeS000G025082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P07AtanP6 = N3.frac (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af0d7aae9481da9e
  have hBridge2 : q11EdgeS000G025082P07AtanP5 = N3.frac (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aadd09e1addd3e11
  have hBridge3 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19225226823 : Int) * (19225226823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (369609346395798673329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P07AtanDown ^ 2) = (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanDown) := pow_two q11EdgeS000G025082P07AtanDown
  have hBridge10 : (q11EdgeS000G025082P07AtanDown ^ 2) = N3.frac (369609346395798673329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6897865532615308400129093418257923098132262179138491732899555977741322708584394754781486528981484097649 : Int) * (369609346395798673329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P07AtanP5 * (q11EdgeS000G025082P07AtanDown ^ 2)) = N3.frac (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P07AtanP5 * (q11EdgeS000G025082P07AtanDown ^ 2)) = q11EdgeS000G025082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P07AtanDown ^ 2) 5 q11EdgeS000G025082P07AtanP5 q11EdgeS000G025082P07AtanP6 q11EdgeS000G025082P07AtanP5_exact hBridge19
def q11EdgeS000G025082P07AtanSeries : QI := ⟨((6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Rat) / (455 * 2 ^ 507)), ((6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G025082P07AtanShifted : QI := ⟨((6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Rat) / (455 * 2 ^ 507)), ((6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G025082P07AtanPositive : QI := ⟨((5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS000G025082P07AtanValue : QI := ⟨((422168508793 : Rat) / 274877906944), ((844337017587 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ff361c5ed45d53ac : q11EdgeS000G025082P07AtanSeries.lo = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88ed55422e426ff6 : q11EdgeS000G025082P07AtanSeries.hi = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanSeries_exact : atser q11EdgeS000G025082P07AtanRatio = q11EdgeS000G025082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P07AtanRatio q11EdgeS000G025082P07AtanDown q11EdgeS000G025082P07AtanUp q11EdgeS000G025082P07AtanH0 q11EdgeS000G025082P07AtanP6 q11EdgeS000G025082P07AtanSeries
    q11EdgeS000G025082P07AtanDown_exact q11EdgeS000G025082P07AtanUp_exact q11EdgeS000G025082P07AtanH0_exact q11EdgeS000G025082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P07AtanDown = N3.frac (19225226823) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G025082P07AtanUp = N3.frac (38450453647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082P07AtanH0 = N3.frac (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1621a6c53422464a
  have hBridge7 : q11EdgeS000G025082P07AtanP6 = N3.frac (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af0d7aae9481da9e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19225226823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19225226823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (19225226823 : Int) * (88224541315379046406451420073948215977539185239058902692939942884912251757908190397279251614955565661770282617464121543 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (1696136818143296945385471601452109885324383509591520883329255922679103024497465444397164094369209808913803783041561877728615747889 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanH0) = N3.frac (1696136818143296945385471601452109885324383509591520883329255922679103024497465444397164094369209808913803783041561877728615747889) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19225226823 : Int) * (2549515571036051833970995578382500082900950914115567621100029136663039321898013713119979932459595030902803543008984887903521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (49015015141938465618477526797533639547587085166260979951042580924255796284057424507896065214743934751830092580955770396924420165343783 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanP6) = N3.frac (49015015141938465618477526797533639547587085166260979951042580924255796284057424507896065214743934751830092580955770396924420165343783) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (49015015141938465618477526797533639547587085166260979951042580924255796284057424507896065214743934751830092580955770396924420165343783 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (49015015141938465618477526797533639547587085166260979951042580924255796284057424507896065214743934751830092580955770396924420165343783 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanP6) / (13 : Rat)) = N3.frac (49015015141938465618477526797533639547587085166260979951042580924255796284057424507896065214743934751830092580955770396924420165343783) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((1696136818143296945385471601452109885324383509591520883329255922679103024497465444397164094369209808913803783041561877728615747889 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (49015015141938465618477526797533639547587085166260979951042580924255796284057424507896065214743934751830092580955770396924420165343783 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanH0) - ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanP6) / (13 : Rat))) = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((1696136818143296945385471601452109885324383509591520883329255922679103024497465444397164094369209808913803783041561877728615747889 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (49015015141938465618477526797533639547587085166260979951042580924255796284057424507896065214743934751830092580955770396924420165343783 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6664136677420412100015161759871238530469356238927423091051867083901365581597963794423340631131158863817667922696843382311228587612729018717801327005635413 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanH0) + ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanP6) / (13 : Rat))) = N3.frac (6664136677420412100015161759871238530469356238927423091051867083901365581597963794423340631131158863817667922696843382311228587612729018717801327005635413) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38450453647 : Int) * 549755813888 - (19225226823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G025082P07AtanUp - q11EdgeS000G025082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((6664136677420412100015161759871238530469356238927423091051867083901365581597963794423340631131158863817667922696843382311228587612729018717801327005635413 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanH0) + ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P07AtanUp - q11EdgeS000G025082P07AtanDown)) = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P07AtanSeries.lo = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff361c5ed45d53ac
  have hBridge52 : q11EdgeS000G025082P07AtanSeries.hi = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88ed55422e426ff6
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanH0) - ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanP6) / (13 : Rat))) = q11EdgeS000G025082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanH0) + ((q11EdgeS000G025082P07AtanDown * q11EdgeS000G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P07AtanUp - q11EdgeS000G025082P07AtanDown)) = q11EdgeS000G025082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ccf08004ffa73811 : q11EdgeS000G025082P07AtanShifted.lo = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9da4fd77a5a3696 : q11EdgeS000G025082P07AtanShifted.hi = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanShifted_exact : atanS q11EdgeS000G025082P07AtanReduced = q11EdgeS000G025082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P07AtanReduced q11EdgeS000G025082P07AtanRatio q11EdgeS000G025082P07AtanIndex q11EdgeS000G025082P07AtanSeries q11EdgeS000G025082P07AtanShifted
    q11EdgeS000G025082P07AtanIndex_exact q11EdgeS000G025082P07AtanRatio_exact q11EdgeS000G025082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P07AtanSeries.lo = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff361c5ed45d53ac
  have hBridge5 : q11EdgeS000G025082P07AtanSeries.hi = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88ed55422e426ff6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P07AtanSeries.lo) = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P07AtanSeries.hi) = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P07AtanShifted.lo = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccf08004ffa73811
  have hBridge17 : q11EdgeS000G025082P07AtanShifted.hi = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9da4fd77a5a3696
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P07AtanSeries.lo) = q11EdgeS000G025082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P07AtanSeries.hi) = q11EdgeS000G025082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6df5ce61f5772921 : q11EdgeS000G025082P07AtanPositive.lo = N3.frac (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f95fe3c1fc750130 : q11EdgeS000G025082P07AtanPositive.hi = N3.frac (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P07AtanPositive_exact : atanP q11EdgeS000G025082P07AtanMagnitude = q11EdgeS000G025082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P07AtanMagnitude q11EdgeS000G025082P07AtanReduced q11EdgeS000G025082P07AtanShifted q11EdgeS000G025082P07AtanPositive
    q11EdgeS000G025082P07AtanReduced_exact q11EdgeS000G025082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P07AtanMagnitude = N3.frac (800570049547551522203) (27996322006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27996322006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27996322006249999999 rfl
  have hInt7 : (1 : Int) * 27996322006250000000 < (800570049547551522203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772573727541301522202 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P07AtanShifted.lo = N3.frac (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccf08004ffa73811
  have hBridge24 : q11EdgeS000G025082P07AtanShifted.hi = N3.frac (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9da4fd77a5a3696
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (6664136677593800233608152051042945896137799924122199965430841921992297761362312444467651343674461998204128963575471465033425854875598748812293046953677653 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P07AtanShifted.hi) = N3.frac (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (6664136677420412096584110699935545937175929363100068322720771122263096985024983129725434891247139148264943357664767949683122106945825090933091915431570603 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P07AtanShifted.lo) = N3.frac (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P07AtanPositive.lo = N3.frac (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6df5ce61f5772921
  have hBridge46 : q11EdgeS000G025082P07AtanPositive.hi = N3.frac (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f95fe3c1fc750130
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P07AtanShifted.hi) = q11EdgeS000G025082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P07AtanShifted.lo) = q11EdgeS000G025082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P07AtanValue_exact : atanI q11EdgeS000G025082P07AtanArgument = q11EdgeS000G025082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P07AtanArgument q11EdgeS000G025082P07AtanMagnitude q11EdgeS000G025082P07AtanPositive q11EdgeS000G025082P07AtanValue
    q11EdgeS000G025082P07AtanMagnitude_exact q11EdgeS000G025082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P07AtanArgument = N3.frac (800570049547551522203) (27996322006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27996322006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27996322006249999999 rfl
  have hInt7 : (0 : Int) * 27996322006250000000 ≤ (800570049547551522203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800570049547551522203 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P07AtanPositive.lo = N3.frac (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6df5ce61f5772921
  have hBridge10 : q11EdgeS000G025082P07AtanPositive.hi = N3.frac (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f95fe3c1fc750130
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1688674035172 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2413716088256495218293049355454914313279226743825387559155608143777263161061218809244787525427497024752183955970720474619563040870249263248918633904470159012133972475904 rfl
  have hInt13 : (5584641250715862591529266818001190027786415140430328715453236132508810116350106361338435882035088601176086111720553366498616581956453574977966427366509686259387372191679 : Int) * 1099511627776 < ((1688674035172 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1222496623151572532820235097808165799656740372750770837365137882794369840316044185071345023420858423254782453399493959729054761200985731475848163100329840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P07AtanPositive.lo) = N3.frac (1688674035172) 1099511627776 := root129_rdn_cert (1688674035172 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1688674035174 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2413716180201141929055960779587177035155130863664928734589096134336136223534944741391279094316664968419810196933594954827144359089937611317825144897885729395861018902527 rfl
  have hInt17 : (5584641250719169707808434998393012012487756986910475667430690450813576604292513278169105487556106897996177242106829741428285808609509131285894230341749800022378881957953 : Int) * 1099511627776 ≤ (1688674035174 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1222496531206925822057323673675903077780836252911229661931649892235496777842318252924853454531690479587156212436619479521473442981297383406941652106914270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS000G025082P07AtanPositive.hi) = N3.frac (1688674035174) 1099511627776 := root129_rup_cert (1688674035174 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P07AtanValue.lo = N3.frac (422168508793) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G025082P07AtanValue.hi = N3.frac (844337017587) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688674035172 : Int) * 274877906944 = (422168508793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P07AtanPositive.lo) = q11EdgeS000G025082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688674035174 : Int) * 549755813888 = (844337017587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P07AtanPositive.hi) = q11EdgeS000G025082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P07 : EV := ⟨⟨((-491680749517 : Rat) / 549755813888), ((-122920187379 : Rat) / 137438953472)⟩, ⟨((544920008207 : Rat) / 2199023255552), ((544920008209 : Rat) / 2199023255552)⟩, ⟨((422168508793 : Rat) / 274877906944), ((844337017587 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G025082P07AtU_exact : edge q11EdgeS000G025082P07U q11EdgeS000G025082Y = q11EdgeS000G025082P07 := by
  refine q11Edge082_exact q11EdgeS000G025082P07U q11EdgeS000G025082Y q11EdgeS000G025082P07LogArgument q11EdgeS000G025082P07AtanArgument q11EdgeS000G025082P07LogValue q11EdgeS000G025082P07AtanValue q11EdgeS000G025082P07
    q11EdgeS000G025082P07LogArgument_exact q11EdgeS000G025082P07AtanArgument_exact q11EdgeS000G025082P07LogValue_exact q11EdgeS000G025082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P07U = N3.frac (800570049547551522203) (625239139313400625625) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (625239139313400625625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625239139313400625624 rfl
  have hInt18 : (0 : Int) * 625239139313400625625 ≤ (800570049547551522203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800570049547551522203 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P07LogValue.lo = N3.frac (544920008207) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082P07LogValue.hi = N3.frac (544920008209) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544920008207 : Int) * (2199023255552 : Int) = (544920008207 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.lo) = N3.frac (544920008207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544920008209 : Int) * (2199023255552 : Int) = (544920008209 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.hi) = N3.frac (544920008209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P07AtanValue.lo = N3.frac (422168508793) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G025082P07AtanValue.hi = N3.frac (844337017587) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544920008207 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654103247345 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654103247345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (274983081526296942756384210944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800570049547551522203 : Int) * (-1654103247345 : Int) * (274983081526296942756384210944000 : Int) = (-264845103736750504173936033660207 : Int) * 625239139313400625625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.lo) - (1 : Rat))) = N3.frac (-264845103736750504173936033660207) (274983081526296942756384210944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (422168508793 : Int) * (2148305324424194865284251648 : Int) = (147739568913340156574453125 : Int) * 1000382622901441001 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.lo) = N3.frac (147739568913340156574453125) (2148305324424194865284251648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274983081526296942756384210944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274983081526296942756384210944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-264845103736750504173936033660207 : Int) * 2148305324424194865284251648 + (147739568913340156574453125 : Int) * 274983081526296942756384210944000) * (274983081526296942756384210944000 : Int) = (-245934438915842964132406033660207 : Int) * 274983081526296942756384210944000 * 2148305324424194865284251648 := rfl
  have hBridge57 : ((q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.lo)) = N3.frac (-245934438915842964132406033660207) (274983081526296942756384210944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544920008209 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654103247343 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654103247343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625239139313400625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800570049547551522203 : Int) * (-1654103247343 : Int) * (1374915407631484713781921054720000 : Int) = (-1324225518682151380770585065256629 : Int) * 625239139313400625625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1324225518682151380770585065256629) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (844337017587 : Int) * (4296610648848389730568503296 : Int) = (295479137827030267173984375 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.hi) = N3.frac (295479137827030267173984375) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1324225518682151380770585065256629 : Int) * 4296610648848389730568503296 + (295479137827030267173984375 : Int) * 1374915407631484713781921054720000) * (1374915407631484713781921054720000 : Int) = (-1229672194577501695274910065256629 : Int) * 1374915407631484713781921054720000 * 4296610648848389730568503296 := rfl
  have hBridge77 : ((q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.hi)) = N3.frac (-1229672194577501695274910065256629) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274983081526296942756384210944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-983361499034 : Int) * 274983081526296942756384210944000 ≤ (-245934438915842964132406033660207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152256151510723886443062380986368 rfl
  have hInt80 : (-245934438915842964132406033660207 : Int) * 1099511627776 < ((-983361499034 : Int)+1) * 274983081526296942756384210944000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122726930015573056313321829957631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.lo))) = N3.frac (-983361499034) 1099511627776 := root129_rdn_cert (-983361499034 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374915407631484713781921054720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-983361499032 : Int)-1) * 1374915407631484713781921054720000 < (-1229672194577501695274910065256629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269966632898949361601085121232895 rfl
  have hInt84 : (-1229672194577501695274910065256629 : Int) * 1099511627776 ≤ (-983361499032 : Int) * 1374915407631484713781921054720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104948774732535352180835933487104 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.hi))) = N3.frac (-983361499032) 1099511627776 := root129_rup_cert (-983361499032 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P07.g.lo = N3.frac (-491680749517) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-983361499034 : Int) * 549755813888 = (-491680749517 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.lo))) = q11EdgeS000G025082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P07.g.hi = N3.frac (-122920187379) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-983361499032 : Int) * 137438953472 = (-122920187379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P07AtanValue.hi))) = q11EdgeS000G025082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P07.l.lo = N3.frac (544920008207) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544920008207 : Int) * 2199023255552 = (544920008207 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.lo) = q11EdgeS000G025082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P07.l.hi = N3.frac (544920008209) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544920008209 : Int) * 2199023255552 = (544920008209 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P07LogValue.hi) = q11EdgeS000G025082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P07.a.lo = N3.frac (422168508793) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (422168508793 : Int) * 274877906944 = (422168508793 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G025082P07AtanValue.lo = q11EdgeS000G025082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P07.a.hi = N3.frac (844337017587) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844337017587 : Int) * 549755813888 = (844337017587 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G025082P07AtanValue.hi = q11EdgeS000G025082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P07_exact : edge (q11EdgeS000G025082X - pinnedEdge 7) q11EdgeS000G025082Y = q11EdgeS000G025082P07 := by
  rw [q11EdgeS000G025082P07U_exact]
  exact q11EdgeS000G025082P07AtU_exact

end Li2Lean.P0.Q11Data
end
