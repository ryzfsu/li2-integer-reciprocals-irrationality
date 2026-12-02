/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082P07U : Rat := ((684376220353178803 : Rat) / 686989165883250625)
def q11EdgeS004G015082P07LogArgument : Rat := ((713668208386089639699727965794762809 : Rat) / 471954114040964444489087916562890625)
def q11EdgeS004G015082P07AtanArgument : Rat := ((684376220353178803 : Rat) / 495275072460937500)
theorem q11EdgeS004G015082P07U_exact : q11EdgeS004G015082X - pinnedEdge 7 = q11EdgeS004G015082P07U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (36 : Int) * 5495913327066005000) * (686989165883250625 : Int) = (684376220353178803 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 7) = N3.frac (684376220353178803) (686989165883250625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P07U = N3.frac (684376220353178803) (686989165883250625) := rfl
  have hInt9 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (684376220353178803 : Int) * 686989165883250625 = (684376220353178803 : Int) * 686989165883250625 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 7) = q11EdgeS004G015082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P07LogArgument_exact : q11EdgeS004G015082P07U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P07LogArgument := by
  have hBridge1 : q11EdgeS004G015082P07U = N3.frac (684376220353178803) (686989165883250625) := rfl
  have hInt2 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (684376220353178803 : Int) * (684376220353178803 : Int) * (471954114040964444489087916562890625 : Int) = (468370810984902748487264586888512809 : Int) * 686989165883250625 * 686989165883250625 := rfl
  have hBridge6 : (q11EdgeS004G015082P07U * q11EdgeS004G015082P07U) = N3.frac (468370810984902748487264586888512809) (471954114040964444489087916562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07U ^ 2) = (q11EdgeS004G015082P07U * q11EdgeS004G015082P07U) := pow_two q11EdgeS004G015082P07U
  have hBridge8 : (q11EdgeS004G015082P07U ^ 2) = N3.frac (468370810984902748487264586888512809) (471954114040964444489087916562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((468370810984902748487264586888512809 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 471954114040964444489087916562890625) * (471954114040964444489087916562890625 : Int) = (713668208386089639699727965794762809 : Int) * 471954114040964444489087916562890625 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P07U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (713668208386089639699727965794762809) (471954114040964444489087916562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P07LogArgument = N3.frac (713668208386089639699727965794762809) (471954114040964444489087916562890625) := rfl
  have hInt23 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (713668208386089639699727965794762809 : Int) * 471954114040964444489087916562890625 = (713668208386089639699727965794762809 : Int) * 471954114040964444489087916562890625 := rfl
  have hBridge26 : ((q11EdgeS004G015082P07U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P07AtanArgument_exact : q11EdgeS004G015082P07U / q11EdgeS004G015082Y = q11EdgeS004G015082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P07U = N3.frac (684376220353178803) (686989165883250625) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495275072460937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (684376220353178803 : Int) * 1099182665413201 * (495275072460937500 : Int) = (684376220353178803 : Int) * 686989165883250625 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P07U / q11EdgeS004G015082Y) = N3.frac (684376220353178803) (495275072460937500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P07AtanArgument = N3.frac (684376220353178803) (495275072460937500) := rfl
  have hInt10 : (495275072460937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (495275072460937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (684376220353178803 : Int) * 495275072460937500 = (684376220353178803 : Int) * 495275072460937500 := rfl
  have hBridge13 : (q11EdgeS004G015082P07U / q11EdgeS004G015082Y) = q11EdgeS004G015082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P07LogK : Int := 1
def q11EdgeS004G015082P07LogDown : Rat := ((831316509539 : Rat) / 1099511627776)
def q11EdgeS004G015082P07LogUp : Rat := ((207829127385 : Rat) / 274877906944)
def q11EdgeS004G015082P07LogY : Rat := ((-268195118237 : Rat) / 1930828137315)
theorem q11EdgeS004G015082P07LogK_exact : logRed q11EdgeS004G015082P07LogArgument = q11EdgeS004G015082P07LogK := by
  have hBridge1 : q11EdgeS004G015082P07LogArgument = N3.frac (713668208386089639699727965794762809) (471954114040964444489087916562890625) := rfl
  have hInt2 : (471954114040964444489087916562890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (55032541024273114258296485230274464 : Int) * 713668208386089639699727965794762809 + (-83217782804024887993537766132048415 : Int) * 471954114040964444489087916562890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P07LogArgument.num = (713668208386089639699727965794762809 : Int) ∧ q11EdgeS004G015082P07LogArgument.den = (471954114040964444489087916562890625 : Nat) := N3.canonical hInt2 (55032541024273114258296485230274464) (-83217782804024887993537766132048415) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 713668208386089639699727965794762809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (713668208386089639699727965794762809 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 713668208386089639699727965794762809 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 118 ≤ 471954114040964444489087916562890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (471954114040964444489087916562890625 : Nat) < 2 ^ (118 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 471954114040964444489087916562890625 = 118 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (943908228081928888978175833125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (713668208386089639699727965794762809 : Int) * 1 * (943908228081928888978175833125781250 : Int) = (713668208386089639699727965794762809 : Int) * 471954114040964444489087916562890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P07LogArgument / pow2z (1 : Int)) = N3.frac (713668208386089639699727965794762809) (943908228081928888978175833125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (943908228081928888978175833125781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943908228081928888978175833125781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (713668208386089639699727965794762809 : Int) * 3 ≤ (4 : Int) * 943908228081928888978175833125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1634628287169446636813519435118836573 rfl
  have hBridge42 : (q11EdgeS004G015082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (943908228081928888978175833125781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943908228081928888978175833125781249 rfl
  have hInt45 : (2 : Int) * 943908228081928888978175833125781250 ≤ (713668208386089639699727965794762809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253188168994411141142832231132725927 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (119 : Int) - 118 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 713668208386089639699727965794762809 : Int) - (Nat.log2 471954114040964444489087916562890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G015082P07LogDown_exact : rdn (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK) = q11EdgeS004G015082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogArgument = N3.frac (713668208386089639699727965794762809) (471954114040964444489087916562890625) := rfl
  have hInt10 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943908228081928888978175833125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (713668208386089639699727965794762809 : Int) * 1 * (943908228081928888978175833125781250 : Int) = (713668208386089639699727965794762809 : Int) * 471954114040964444489087916562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK) = N3.frac (713668208386089639699727965794762809) (943908228081928888978175833125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (943908228081928888978175833125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (831316509539 : Int) * 943908228081928888978175833125781250 ≤ (713668208386089639699727965794762809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359568713951865593861104956963839034 rfl
  have hInt18 : (713668208386089639699727965794762809 : Int) * 1099511627776 < ((831316509539 : Int)+1) * 943908228081928888978175833125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584339514130063295117070876161942215 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK)) = N3.frac (831316509539) 1099511627776 := root129_rdn_cert (831316509539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P07LogDown = N3.frac (831316509539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (831316509539 : Int) * 1099511627776 = (831316509539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK)) = q11EdgeS004G015082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P07LogUp_exact : rup (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK) = q11EdgeS004G015082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogArgument = N3.frac (713668208386089639699727965794762809) (471954114040964444489087916562890625) := rfl
  have hInt10 : (471954114040964444489087916562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943908228081928888978175833125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (713668208386089639699727965794762809 : Int) * 1 * (943908228081928888978175833125781250 : Int) = (713668208386089639699727965794762809 : Int) * 471954114040964444489087916562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK) = N3.frac (713668208386089639699727965794762809) (943908228081928888978175833125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (943908228081928888978175833125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((831316509540 : Int)-1) * 943908228081928888978175833125781250 < (713668208386089639699727965794762809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359568713951865593861104956963839033 rfl
  have hInt18 : (713668208386089639699727965794762809 : Int) * 1099511627776 ≤ (831316509540 : Int) * 943908228081928888978175833125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584339514130063295117070876161942216 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK)) = N3.frac (831316509540) 1099511627776 := root129_rup_cert (831316509540 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P07LogUp = N3.frac (207829127385) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (831316509540 : Int) * 274877906944 = (207829127385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P07LogArgument / pow2z q11EdgeS004G015082P07LogK)) = q11EdgeS004G015082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P07LogY_exact : logCoordinate q11EdgeS004G015082P07LogDown = q11EdgeS004G015082P07LogY := by
  have hBridge1 : q11EdgeS004G015082P07LogDown = N3.frac (831316509539) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((831316509539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-268195118237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P07LogDown - (1 : Rat)) = N3.frac (-268195118237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((831316509539 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1930828137315 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P07LogDown + (1 : Rat)) = N3.frac (1930828137315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-268195118237 : Int) * 1099511627776 * (1930828137315 : Int) = (-268195118237 : Int) * 1099511627776 * (1930828137315 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P07LogDown - (1 : Rat)) / (q11EdgeS004G015082P07LogDown + (1 : Rat))) = N3.frac (-268195118237) (1930828137315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P07LogDown = ((q11EdgeS004G015082P07LogDown - (1 : Rat)) / (q11EdgeS004G015082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P07LogDown = N3.frac (-268195118237) (1930828137315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt23 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-268195118237 : Int) * 1930828137315 = (-268195118237 : Int) * 1930828137315 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P07LogDown = q11EdgeS004G015082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P07LogH0 : Rat := ((2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708 : Rat) / 2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625)
def q11EdgeS004G015082P07LogH1 : Rat := ((238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107 : Rat) / 708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625)
def q11EdgeS004G015082P07LogH2 : Rat := ((38529852572152183136027413884220394974393599457525542060025569761964754528 : Rat) / 189991050722959570990305375994924329540066688224468802828217431224403640625)
def q11EdgeS004G015082P07LogH3 : Rat := ((7391250059730751177502869007205014772470479045387 : Rat) / 50961934640114827523434539735220979101234122035625)
def q11EdgeS004G015082P07LogH4 : Rat := ((1542830661012439375533148 : Rat) / 13669690084773479149833825)
def q11EdgeS004G015082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P07LogP1 : Rat := ((71928621446158409988169 : Rat) / 3728097295847312495409225)
def q11EdgeS004G015082P07LogP2 : Rat := ((5173726583144759555060571773069099702719972561 : Rat) / 13898709447304043870027601745969357936700215100625)
def q11EdgeS004G015082P07LogP3 : Rat := ((372139020864946024221468862821331784995626294320403495476508014630809 : Rat) / 51815741106261701179174193453161180783654551333946037134968390333928265625)
def q11EdgeS004G015082P07LogP4 : Rat := ((26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721 : Rat) / 193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625)
def q11EdgeS004G015082P07LogP5 : Rat := ((1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849 : Rat) / 720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625)
def q11EdgeS004G015082P07LogP6 : Rat := ((138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481 : Rat) / 2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625)
theorem q11EdgeS004G015082P07LogH6_exact : hsum (q11EdgeS004G015082P07LogY ^ 2) 6 0 = q11EdgeS004G015082P07LogH6 := by
  have hBridge1 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt2 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge6 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge8 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P07LogH5_exact : hsum (q11EdgeS004G015082P07LogY ^ 2) 5 1 = q11EdgeS004G015082P07LogH5 := by
  have hBridge1 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt2 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge6 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge8 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71928621446158409988169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3728097295847312495409225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH6)) = q11EdgeS004G015082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 5 0 q11EdgeS004G015082P07LogH6 q11EdgeS004G015082P07LogH5 q11EdgeS004G015082P07LogH6_exact hBridge32
theorem q11EdgeS004G015082P07LogH4_exact : hsum (q11EdgeS004G015082P07LogY ^ 2) 4 2 = q11EdgeS004G015082P07LogH4 := by
  have hBridge1 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt2 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge6 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge8 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogH4 = N3.frac (1542830661012439375533148) (13669690084773479149833825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41009070254320437449501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71928621446158409988169 : Int) * (1 : Int) * (41009070254320437449501475 : Int) = (71928621446158409988169 : Int) * 3728097295847312495409225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH5) = N3.frac (71928621446158409988169) (41009070254320437449501475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41009070254320437449501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13669690084773479149833825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41009070254320437449501475 + (71928621446158409988169 : Int) * 9) * (13669690084773479149833825 : Int) = (1542830661012439375533148 : Int) * 9 * 41009070254320437449501475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH5)) = N3.frac (1542830661012439375533148) (13669690084773479149833825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13669690084773479149833825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13669690084773479149833825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1542830661012439375533148 : Int) * 13669690084773479149833825 = (1542830661012439375533148 : Int) * 13669690084773479149833825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH5)) = q11EdgeS004G015082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 4 1 q11EdgeS004G015082P07LogH5 q11EdgeS004G015082P07LogH4 q11EdgeS004G015082P07LogH5_exact hBridge32
theorem q11EdgeS004G015082P07LogH3_exact : hsum (q11EdgeS004G015082P07LogY ^ 2) 3 3 = q11EdgeS004G015082P07LogH3 := by
  have hBridge1 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt2 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge6 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge8 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogH3 = N3.frac (7391250059730751177502869007205014772470479045387) (50961934640114827523434539735220979101234122035625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P07LogH4 = N3.frac (1542830661012439375533148) (13669690084773479149833825) := rfl
  have hInt19 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13669690084773479149833825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50961934640114827523434539735220979101234122035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71928621446158409988169 : Int) * (1542830661012439375533148 : Int) * (50961934640114827523434539735220979101234122035625 : Int) = (110973682571490102726506187887732043722747326012 : Int) * 3728097295847312495409225 * 13669690084773479149833825 := rfl
  have hBridge23 : ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH4) = N3.frac (110973682571490102726506187887732043722747326012) (50961934640114827523434539735220979101234122035625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50961934640114827523434539735220979101234122035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50961934640114827523434539735220979101234122035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50961934640114827523434539735220979101234122035625 + (110973682571490102726506187887732043722747326012 : Int) * 7) * (50961934640114827523434539735220979101234122035625 : Int) = (7391250059730751177502869007205014772470479045387 : Int) * 7 * 50961934640114827523434539735220979101234122035625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH4)) = N3.frac (7391250059730751177502869007205014772470479045387) (50961934640114827523434539735220979101234122035625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50961934640114827523434539735220979101234122035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50961934640114827523434539735220979101234122035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7391250059730751177502869007205014772470479045387 : Int) * 50961934640114827523434539735220979101234122035625 = (7391250059730751177502869007205014772470479045387 : Int) * 50961934640114827523434539735220979101234122035625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH4)) = q11EdgeS004G015082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 3 2 q11EdgeS004G015082P07LogH4 q11EdgeS004G015082P07LogH3 q11EdgeS004G015082P07LogH4_exact hBridge32
theorem q11EdgeS004G015082P07LogH2_exact : hsum (q11EdgeS004G015082P07LogY ^ 2) 2 4 = q11EdgeS004G015082P07LogH2 := by
  have hBridge1 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt2 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge6 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge8 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogH2 = N3.frac (38529852572152183136027413884220394974393599457525542060025569761964754528) (189991050722959570990305375994924329540066688224468802828217431224403640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P07LogH3 = N3.frac (7391250059730751177502869007205014772470479045387) (50961934640114827523434539735220979101234122035625) := rfl
  have hInt19 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50961934640114827523434539735220979101234122035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71928621446158409988169 : Int) * (7391250059730751177502869007205014772470479045387 : Int) * (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) = (531642427560268937966338685235529066380261812631781494382083517084026403 : Int) * 3728097295847312495409225 * 50961934640114827523434539735220979101234122035625 := rfl
  have hBridge23 : ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH3) = N3.frac (531642427560268937966338685235529066380261812631781494382083517084026403) (189991050722959570990305375994924329540066688224468802828217431224403640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189991050722959570990305375994924329540066688224468802828217431224403640625 + (531642427560268937966338685235529066380261812631781494382083517084026403 : Int) * 5) * (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) = (38529852572152183136027413884220394974393599457525542060025569761964754528 : Int) * 5 * 189991050722959570990305375994924329540066688224468802828217431224403640625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH3)) = N3.frac (38529852572152183136027413884220394974393599457525542060025569761964754528) (189991050722959570990305375994924329540066688224468802828217431224403640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38529852572152183136027413884220394974393599457525542060025569761964754528 : Int) * 189991050722959570990305375994924329540066688224468802828217431224403640625 = (38529852572152183136027413884220394974393599457525542060025569761964754528 : Int) * 189991050722959570990305375994924329540066688224468802828217431224403640625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH3)) = q11EdgeS004G015082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 2 3 q11EdgeS004G015082P07LogH3 q11EdgeS004G015082P07LogH2 q11EdgeS004G015082P07LogH3_exact hBridge32
theorem q11EdgeS004G015082P07LogH1_exact : hsum (q11EdgeS004G015082P07LogY ^ 2) 1 5 = q11EdgeS004G015082P07LogH1 := by
  have hBridge1 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt2 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge6 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge8 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogH1 = N3.frac (238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107) (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P07LogH2 = N3.frac (38529852572152183136027413884220394974393599457525542060025569761964754528) (189991050722959570990305375994924329540066688224468802828217431224403640625) := rfl
  have hInt19 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189991050722959570990305375994924329540066688224468802828217431224403640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71928621446158409988169 : Int) * (38529852572152183136027413884220394974393599457525542060025569761964754528 : Int) * (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) = (2771399180038627295783888919105898886896817097889387867859546162424571120032656728398975469179232 : Int) * 3728097295847312495409225 * 189991050722959570990305375994924329540066688224468802828217431224403640625 := rfl
  have hBridge23 : ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH2) = N3.frac (2771399180038627295783888919105898886896817097889387867859546162424571120032656728398975469179232) (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 + (2771399180038627295783888919105898886896817097889387867859546162424571120032656728398975469179232 : Int) * 3) * (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) = (238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107 : Int) * 3 * 708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH2)) = N3.frac (238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107) (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107 : Int) * 708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 = (238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107 : Int) * 708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH2)) = q11EdgeS004G015082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 1 4 q11EdgeS004G015082P07LogH2 q11EdgeS004G015082P07LogH1 q11EdgeS004G015082P07LogH2_exact hBridge32
theorem q11EdgeS004G015082P07LogH0_exact : hsum (q11EdgeS004G015082P07LogY ^ 2) 0 6 = q11EdgeS004G015082P07LogH0 := by
  have hBridge1 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt2 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge6 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge8 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P07LogH0 = N3.frac (2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708) (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P07LogH1 = N3.frac (238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107) (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625) := rfl
  have hInt19 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71928621446158409988169 : Int) * (238873106658523681394720375279993807577793941424412559020413321789839892617643403826018538539101107 : Int) * (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) = (17181813262508771754266824188030474822554473667629660581515603481958975493577980941714560625997905880546894398903764803083 : Int) * 3728097295847312495409225 * 708305122435455162296809459082663726072691372979569513457661326882245964492832241292858689209765625 := rfl
  have hBridge23 : ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH1) = N3.frac (17181813262508771754266824188030474822554473667629660581515603481958975493577980941714560625997905880546894398903764803083) (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 + (17181813262508771754266824188030474822554473667629660581515603481958975493577980941714560625997905880546894398903764803083 : Int) * 1) * (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) = (2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708 : Int) * 1 * 2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH1)) = N3.frac (2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708) (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708 : Int) * 2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 = (2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708 : Int) * 2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P07LogY ^ 2) * q11EdgeS004G015082P07LogH1)) = q11EdgeS004G015082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 0 5 q11EdgeS004G015082P07LogH1 q11EdgeS004G015082P07LogH0 q11EdgeS004G015082P07LogH1_exact hBridge32
theorem q11EdgeS004G015082P07LogP0_exact : (q11EdgeS004G015082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P07LogP0 := by
  have hBridge1 : q11EdgeS004G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P07LogP1_exact : (q11EdgeS004G015082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P07LogP1 := by
  have hBridge1 : q11EdgeS004G015082P07LogP1 = N3.frac (71928621446158409988169) (3728097295847312495409225) := rfl
  have hBridge2 : q11EdgeS004G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt4 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge8 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge10 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (71928621446158409988169 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1 * 3728097295847312495409225 := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogP0 * (q11EdgeS004G015082P07LogY ^ 2)) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71928621446158409988169 : Int) * 3728097295847312495409225 = (71928621446158409988169 : Int) * 3728097295847312495409225 := rfl
  have hBridge19 : (q11EdgeS004G015082P07LogP0 * (q11EdgeS004G015082P07LogY ^ 2)) = q11EdgeS004G015082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 0 q11EdgeS004G015082P07LogP0 q11EdgeS004G015082P07LogP1 q11EdgeS004G015082P07LogP0_exact hBridge19
theorem q11EdgeS004G015082P07LogP2_exact : (q11EdgeS004G015082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P07LogP2 := by
  have hBridge1 : q11EdgeS004G015082P07LogP2 = N3.frac (5173726583144759555060571773069099702719972561) (13898709447304043870027601745969357936700215100625) := rfl
  have hBridge2 : q11EdgeS004G015082P07LogP1 = N3.frac (71928621446158409988169) (3728097295847312495409225) := rfl
  have hBridge3 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt4 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge8 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge10 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge9.trans hBridge8
  have hInt11 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13898709447304043870027601745969357936700215100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71928621446158409988169 : Int) * (71928621446158409988169 : Int) * (13898709447304043870027601745969357936700215100625 : Int) = (5173726583144759555060571773069099702719972561 : Int) * 3728097295847312495409225 * 3728097295847312495409225 := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogP1 * (q11EdgeS004G015082P07LogY ^ 2)) = N3.frac (5173726583144759555060571773069099702719972561) (13898709447304043870027601745969357936700215100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13898709447304043870027601745969357936700215100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13898709447304043870027601745969357936700215100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5173726583144759555060571773069099702719972561 : Int) * 13898709447304043870027601745969357936700215100625 = (5173726583144759555060571773069099702719972561 : Int) * 13898709447304043870027601745969357936700215100625 := rfl
  have hBridge19 : (q11EdgeS004G015082P07LogP1 * (q11EdgeS004G015082P07LogY ^ 2)) = q11EdgeS004G015082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 1 q11EdgeS004G015082P07LogP1 q11EdgeS004G015082P07LogP2 q11EdgeS004G015082P07LogP1_exact hBridge19
theorem q11EdgeS004G015082P07LogP3_exact : (q11EdgeS004G015082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P07LogP3 := by
  have hBridge1 : q11EdgeS004G015082P07LogP3 = N3.frac (372139020864946024221468862821331784995626294320403495476508014630809) (51815741106261701179174193453161180783654551333946037134968390333928265625) := rfl
  have hBridge2 : q11EdgeS004G015082P07LogP2 = N3.frac (5173726583144759555060571773069099702719972561) (13898709447304043870027601745969357936700215100625) := rfl
  have hBridge3 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt4 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge8 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge10 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge9.trans hBridge8
  have hInt11 : (13898709447304043870027601745969357936700215100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51815741106261701179174193453161180783654551333946037134968390333928265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5173726583144759555060571773069099702719972561 : Int) * (71928621446158409988169 : Int) * (51815741106261701179174193453161180783654551333946037134968390333928265625 : Int) = (372139020864946024221468862821331784995626294320403495476508014630809 : Int) * 13898709447304043870027601745969357936700215100625 * 3728097295847312495409225 := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogP2 * (q11EdgeS004G015082P07LogY ^ 2)) = N3.frac (372139020864946024221468862821331784995626294320403495476508014630809) (51815741106261701179174193453161180783654551333946037134968390333928265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51815741106261701179174193453161180783654551333946037134968390333928265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51815741106261701179174193453161180783654551333946037134968390333928265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372139020864946024221468862821331784995626294320403495476508014630809 : Int) * 51815741106261701179174193453161180783654551333946037134968390333928265625 = (372139020864946024221468862821331784995626294320403495476508014630809 : Int) * 51815741106261701179174193453161180783654551333946037134968390333928265625 := rfl
  have hBridge19 : (q11EdgeS004G015082P07LogP2 * (q11EdgeS004G015082P07LogY ^ 2)) = q11EdgeS004G015082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 2 q11EdgeS004G015082P07LogP2 q11EdgeS004G015082P07LogP3 q11EdgeS004G015082P07LogP2_exact hBridge19
theorem q11EdgeS004G015082P07LogP4_exact : (q11EdgeS004G015082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P07LogP4 := by
  have hBridge1 : q11EdgeS004G015082P07LogP4 = N3.frac (26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721) (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625) := rfl
  have hBridge2 : q11EdgeS004G015082P07LogP3 = N3.frac (372139020864946024221468862821331784995626294320403495476508014630809) (51815741106261701179174193453161180783654551333946037134968390333928265625) := rfl
  have hBridge3 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt4 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge8 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge10 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge9.trans hBridge8
  have hInt11 : (51815741106261701179174193453161180783654551333946037134968390333928265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372139020864946024221468862821331784995626294320403495476508014630809 : Int) * (71928621446158409988169 : Int) * (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 : Int) = (26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721 : Int) * 51815741106261701179174193453161180783654551333946037134968390333928265625 * 3728097295847312495409225 := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogP3 * (q11EdgeS004G015082P07LogY ^ 2)) = N3.frac (26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721) (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721 : Int) * 193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 = (26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721 : Int) * 193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 := rfl
  have hBridge19 : (q11EdgeS004G015082P07LogP3 * (q11EdgeS004G015082P07LogY ^ 2)) = q11EdgeS004G015082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 3 q11EdgeS004G015082P07LogP3 q11EdgeS004G015082P07LogP4 q11EdgeS004G015082P07LogP3_exact hBridge19
theorem q11EdgeS004G015082P07LogP5_exact : (q11EdgeS004G015082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P07LogP5 := by
  have hBridge1 : q11EdgeS004G015082P07LogP5 = N3.frac (1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849) (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625) := rfl
  have hBridge2 : q11EdgeS004G015082P07LogP4 = N3.frac (26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721) (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625) := rfl
  have hBridge3 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt4 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge8 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge10 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge9.trans hBridge8
  have hInt11 : (193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26767446757138748605341220043795423966513195541878063673104958799978229889344914132592898721 : Int) * (71928621446158409988169 : Int) * (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 : Int) = (1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849 : Int) * 193174124300578680626402579749817379838006738085337140033907634604248899407136065807143278875390625 * 3728097295847312495409225 := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogP4 * (q11EdgeS004G015082P07LogY ^ 2)) = N3.frac (1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849) (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849 : Int) * 720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 = (1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849 : Int) * 720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 := rfl
  have hBridge19 : (q11EdgeS004G015082P07LogP4 * (q11EdgeS004G015082P07LogY ^ 2)) = q11EdgeS004G015082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 4 q11EdgeS004G015082P07LogP4 q11EdgeS004G015082P07LogP5 q11EdgeS004G015082P07LogP4_exact hBridge19
theorem q11EdgeS004G015082P07LogP6_exact : (q11EdgeS004G015082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P07LogP6 := by
  have hBridge1 : q11EdgeS004G015082P07LogP6 = N3.frac (138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481) (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625) := rfl
  have hBridge2 : q11EdgeS004G015082P07LogP5 = N3.frac (1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849) (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625) := rfl
  have hBridge3 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hInt4 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge8 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge10 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge9.trans hBridge8
  have hInt11 : (720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1925345544874433577455861756772812159471749081467913776192222160559557715958852581402878752557530932549687025231849 : Int) * (71928621446158409988169 : Int) * (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 : Int) = (138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481 : Int) * 720171930432659995487575495988585593819654294050742073261554103279215470992921394961141086236194448107175607866141103515625 * 3728097295847312495409225 := rfl
  have hBridge15 : (q11EdgeS004G015082P07LogP5 * (q11EdgeS004G015082P07LogY ^ 2)) = N3.frac (138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481) (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481 : Int) * 2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 = (138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481 : Int) * 2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 := rfl
  have hBridge19 : (q11EdgeS004G015082P07LogP5 * (q11EdgeS004G015082P07LogY ^ 2)) = q11EdgeS004G015082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07LogY ^ 2) 5 q11EdgeS004G015082P07LogP5 q11EdgeS004G015082P07LogP6 q11EdgeS004G015082P07LogP5_exact hBridge19
def q11EdgeS004G015082P07LogPositive : QI := ⟨((28418004699 : Rat) / 68719476736), ((454688075219 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P07LogPositive_exact : logPos q11EdgeS004G015082P07LogArgument q11EdgeS004G015082P07LogK = q11EdgeS004G015082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P07LogArgument q11EdgeS004G015082P07LogK q11EdgeS004G015082P07LogDown q11EdgeS004G015082P07LogUp q11EdgeS004G015082P07LogY q11EdgeS004G015082P07LogH0 q11EdgeS004G015082P07LogP6 q11EdgeS004G015082P07LogPositive
    q11EdgeS004G015082P07LogDown_exact q11EdgeS004G015082P07LogUp_exact q11EdgeS004G015082P07LogY_exact q11EdgeS004G015082P07LogH0_exact q11EdgeS004G015082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P07LogDown = N3.frac (831316509539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P07LogUp = N3.frac (207829127385) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G015082P07LogY = N3.frac (-268195118237) (1930828137315) := rfl
  have hBridge7 : q11EdgeS004G015082P07LogH0 = N3.frac (2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708) (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625) := rfl
  have hBridge8 : q11EdgeS004G015082P07LogP6 = N3.frac (138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481) (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (831316509539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831316509538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1930828137315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930828137314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-268195118237 : Int) * 1 < (0 : Int) * 1930828137315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268195118236 rfl
  have hBridge16 : q11EdgeS004G015082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082P07LogY) = N3.frac (268195118237) (1930828137315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-268195118237) (1930828137315))
  have hInt18 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-268195118237 : Int) * (2657812224848928755208710309479510985494620218520350595873880648839082369134289762465898543492044215606857456574754477693708 : Int) * (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 : Int) = (-712812263895102476965989291063138310683670061433476205251088824955423972776552922175560304552294885273513056274071370174309196130952796 : Int) * 1930828137315 * 2640630411586419983454443485291480510672065744852720935292365045357123393640711781524183982866046309726310562175850712890625 := rfl
  have hBridge22 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0) = N3.frac (-712812263895102476965989291063138310683670061433476205251088824955423972776552922175560304552294885273513056274071370174309196130952796) (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-712812263895102476965989291063138310683670061433476205251088824955423972776552922175560304552294885273513056274071370174309196130952796 : Int) * (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 : Int) = (-1425624527790204953931978582126276621367340122866952410502177649910847945553105844351120609104589770547026112548142740348618392261905592 : Int) * 1 * 5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) = N3.frac (-1425624527790204953931978582126276621367340122866952410502177649910847945553105844351120609104589770547026112548142740348618392261905592) (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5184024522817814319404920775043586668526421282746126823194675544872805615473421814675116083467449801618686404504001016510617583081949082193374488466922607421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268195118237 : Int) * (138487450850320732361478995958215491849519303742206563116383783954860380514716759396452479907258191916416977577196564562305284004571994481 : Int) * (5184024522817814319404920775043586668526421282746126823194675544872805615473421814675116083467449801618686404504001016510617583081949082193374488466922607421875 : Int) = (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997 : Int) * 1930828137315 * 2684871026391138584330518341197900924855375924852022915629537631111028946888320436986306019331001392761152291921587034835777135305274083320556640625 := rfl
  have hBridge32 : ((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) = N3.frac (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997) (5184024522817814319404920775043586668526421282746126823194675544872805615473421814675116083467449801618686404504001016510617583081949082193374488466922607421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1930828137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-268195118237 : Int) * (-268195118237 : Int) * (3728097295847312495409225 : Int) = (71928621446158409988169 : Int) * 1930828137315 * 1930828137315 := rfl
  have hBridge37 : (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) = N3.frac (71928621446158409988169) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082P07LogY ^ 2) = (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogY) := pow_two q11EdgeS004G015082P07LogY
  have hBridge39 : (q11EdgeS004G015082P07LogY ^ 2) = N3.frac (71928621446158409988169) (3728097295847312495409225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3728097295847312495409225 - (71928621446158409988169 : Int) * 1) * (3728097295847312495409225 : Int) = (3656168674401154085421056 : Int) * 1 * 3728097295847312495409225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2)) = N3.frac (3656168674401154085421056) (3728097295847312495409225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5184024522817814319404920775043586668526421282746126823194675544872805615473421814675116083467449801618686404504001016510617583081949082193374488466922607421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3728097295847312495409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5084005744368895808571477921943937945162824952303815462763844001168392813459899444870187271394930546014059093336509090022656745304209697337231435366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3656168674401154085421056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997 : Int) * 3728097295847312495409225 * (5084005744368895808571477921943937945162824952303815462763844001168392813459899444870187271394930546014059093336509090022656745304209697337231435366400000000000 : Int) = (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997 : Int) * 5184024522817814319404920775043586668526421282746126823194675544872805615473421814675116083467449801618686404504001016510617583081949082193374488466922607421875 * (3656168674401154085421056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))) = N3.frac (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997) (5084005744368895808571477921943937945162824952303815462763844001168392813459899444870187271394930546014059093336509090022656745304209697337231435366400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5084005744368895808571477921943937945162824952303815462763844001168392813459899444870187271394930546014059093336509090022656745304209697337231435366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997 : Int) * (2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 : Int) = (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997 : Int) * 1 * 5084005744368895808571477921943937945162824952303815462763844001168392813459899444870187271394930546014059093336509090022656745304209697337231435366400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2)))) = N3.frac (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997) (2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G015082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G015082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((207829127385 : Int) * 1099511627776 - (831316509539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G015082P07LogUp - q11EdgeS004G015082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (831316509539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (831316509539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (831316509539 : Int) = (1 : Int) * 1099511627776 * (831316509539 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082P07LogUp - q11EdgeS004G015082P07LogDown) / q11EdgeS004G015082P07LogDown) = N3.frac (1) (831316509539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5592406318805785389428625714138331739679107447534197009040228401285232094805889389357205998534423600615465002670159999024922419834630667070954578903040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1425624527790204953931978582126276621367340122866952410502177649910847945553105844351120609104589770547026112548142740348618392261905592 : Int) * 2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 - (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997 : Int) * 5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875) * (5592406318805785389428625714138331739679107447534197009040228401285232094805889389357205998534423600615465002670159999024922419834630667070954578903040000000000 : Int) = (-1563697122071057118222878805082923877220574936777854500278994162517325334021924528067407303130464032864769111001066284896244978321281856810585919564715226473539 : Int) * 5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 * 2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) = N3.frac (-1563697122071057118222878805082923877220574936777854500278994162517325334021924528067407303130464032864769111001066284896244978321281856810585919564715226473539) (5592406318805785389428625714138331739679107447534197009040228401285232094805889389357205998534423600615465002670159999024922419834630667070954578903040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5592406318805785389428625714138331739679107447534197009040228401285232094805889389357205998534423600615465002670159999024922419834630667070954578903040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1563697122071057118222878805082923877220574936777854500278994162517325334021924528067407303130464032864769111001066284896244978321281856810585919564715226473539 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5592406318805785389428625714138331739679107447534197009040228401285232094805889389357205998534423600615465002670159999024922419834630667070954578903040000000000) * (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 : Int) = (112923024919667757749710271765666824432752111958607511040117172768804116528138714617002190435070982344494774978555731012312510671522219681635144216551621959525228185641 : Int) * 5592406318805785389428625714138331739679107447534197009040228401285232094805889389357205998534423600615465002670159999024922419834630667070954578903040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) + ((q11EdgeS004G015082P07LogK : Rat) * L2.lo)) = N3.frac (112923024919667757749710271765666824432752111958607511040117172768804116528138714617002190435070982344494774978555731012312510671522219681635144216551621959525228185641) (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1425624527790204953931978582126276621367340122866952410502177649910847945553105844351120609104589770547026112548142740348618392261905592 : Int) * 2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 + (37141658255142495005059291545205648948106939478755005762275952129643243222971272204897053607078977575510288922710410427777669796896050908410706449997 : Int) * 5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875) * (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 : Int) = (-7818485609538169109501259135303314972108350407030919832862360685816555723257471289431668527144584984968108048344105068181595862195300548521216477838540590467761 : Int) * 5098603498940749090802636233865285914259569680937197212500061845467910051109907045471115391262606071367381790213208325446120328076171875 * 2542002872184447904285738960971968972581412476151907731381922000584196406729949722435093635697465273007029546668254545011328372652104848668615717683200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) = N3.frac (-7818485609538169109501259135303314972108350407030919832862360685816555723257471289431668527144584984968108048344105068181595862195300548521216477838540590467761) (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (831316509539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7818485609538169109501259135303314972108350407030919832862360685816555723257471289431668527144584984968108048344105068181595862195300548521216477838540590467761 : Int) * 831316509539 + (1 : Int) * 27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000) * (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 : Int) = (-7818485609504533266506230622555683780533255094639596729884325357830497286612204735339656895638309003372283197567651005911984348403260594981374508481740590467761 : Int) * 27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 * 831316509539 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) + ((q11EdgeS004G015082P07LogUp - q11EdgeS004G015082P07LogDown) / q11EdgeS004G015082P07LogDown)) = N3.frac (-7818485609504533266506230622555683780533255094639596729884325357830497286612204735339656895638309003372283197567651005911984348403260594981374508481740590467761) (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7818485609504533266506230622555683780533255094639596729884325357830497286612204735339656895638309003372283197567651005911984348403260594981374508481740590467761 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000) * (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 : Int) = (112923024927975885919984934211496556195611122874822036725752338706243573252187728747898731260149503906002083449555267502276552353323972504551938175936472498932345108439 : Int) * 27962031594028926947143128570691658698395537237670985045201142006426160474029446946786029992672118003077325013350799995124612099173153335354772894515200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) + ((q11EdgeS004G015082P07LogUp - q11EdgeS004G015082P07LogDown) / q11EdgeS004G015082P07LogDown)) + ((q11EdgeS004G015082P07LogK : Rat) * L2.hi)) = N3.frac (112923024927975885919984934211496556195611122874822036725752338706243573252187728747898731260149503906002083449555267502276552353323972504551938175936472498932345108439) (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (454688075184 : Int) * 273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 ≤ (112923024919667757749710271765666824432752111958607511040117172768804116528138714617002190435070982344494774978555731012312510671522219681635144216551621959525228185641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204253847075299647162427735400363563866037993255876447113691866196994628855558548230060782927882033724698549371894824446184500726156450180000957418570430531971019964416 rfl
  have hInt115 : (112923024919667757749710271765666824432752111958607511040117172768804116528138714617002190435070982344494774978555731012312510671522219681635144216551621959525228185641 : Int) * 1099511627776 < ((454688075184 : Int)+1) * 273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68812867710139092555766879547797165610480925080754266218350536209510844523635269609646541219306618649103452711609081756204289304831375360572996629429569468028980035583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) + ((q11EdgeS004G015082P07LogK : Rat) * L2.lo))) = N3.frac (454688075184) 1099511627776 := root129_rdn_cert (454688075184 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((454688075219 : Int)-1) * 273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 < (112923024927975885919984934211496556195611122874822036725752338706243573252187728747898731260149503906002083449555267502276552353323972504551938175936472498932345108439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54869072640717099566996620681459873740781058438915954166176228484048506633050278509735087031881894084684534354634970830723522527817584290927568004561192276756124401663 rfl
  have hInt119 : (112923024927975885919984934211496556195611122874822036725752338706243573252187728747898731260149503906002083449555267502276552353323972504551938175936472498932345108439 : Int) * 1099511627776 ≤ (454688075219 : Int) * 273066714785438739718194614948160729476518918336630713332042402406505473379193817839707324147188652373802002083503906202388790030987825540573954048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218197642144721640151197994266700855735737859897714759165866173922456966746143539329972237115306758289117467728868935371665267503170241249646386043438807723243875598336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) + ((q11EdgeS004G015082P07LogUp - q11EdgeS004G015082P07LogDown) / q11EdgeS004G015082P07LogDown)) + ((q11EdgeS004G015082P07LogK : Rat) * L2.hi))) = N3.frac (454688075219) 1099511627776 := root129_rup_cert (454688075219 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082P07LogPositive.lo = N3.frac (28418004699) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G015082P07LogPositive.hi = N3.frac (454688075219) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (454688075184 : Int) * 68719476736 = (28418004699 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) + ((q11EdgeS004G015082P07LogK : Rat) * L2.lo))) = q11EdgeS004G015082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (454688075219 : Int) * 1099511627776 = (454688075219 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082P07LogY * q11EdgeS004G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P07LogY) * q11EdgeS004G015082P07LogP6) / ((1 : Rat) - (q11EdgeS004G015082P07LogY ^ 2))))) + ((q11EdgeS004G015082P07LogUp - q11EdgeS004G015082P07LogDown) / q11EdgeS004G015082P07LogDown)) + ((q11EdgeS004G015082P07LogK : Rat) * L2.hi))) = q11EdgeS004G015082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082P07LogValue : QI := ⟨((28418004699 : Rat) / 68719476736), ((454688075219 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P07LogValue_exact : logI q11EdgeS004G015082P07LogArgument = q11EdgeS004G015082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P07LogArgument q11EdgeS004G015082P07LogK q11EdgeS004G015082P07LogPositive q11EdgeS004G015082P07LogValue q11EdgeS004G015082P07LogK_exact q11EdgeS004G015082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P07LogArgument = N3.frac (713668208386089639699727965794762809) (471954114040964444489087916562890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (471954114040964444489087916562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471954114040964444489087916562890624 rfl
  have hInt7 : (0 : Int) * 471954114040964444489087916562890625 < (713668208386089639699727965794762809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713668208386089639699727965794762808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P07LogPositive.lo = N3.frac (28418004699) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G015082P07LogPositive.hi = N3.frac (454688075219) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082P07LogValue.lo = N3.frac (28418004699) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G015082P07LogValue.hi = N3.frac (454688075219) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (28418004699 : Int) * 68719476736 = (28418004699 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G015082P07LogPositive.lo = q11EdgeS004G015082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (454688075219 : Int) * 1099511627776 = (454688075219 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082P07LogPositive.hi = q11EdgeS004G015082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P07AtanMagnitude : Rat := ((684376220353178803 : Rat) / 495275072460937500)
def q11EdgeS004G015082P07AtanReduced : Rat := ((495275072460937500 : Rat) / 684376220353178803)
def q11EdgeS004G015082P07AtanRatio : Rat := ((-72028371215786409 : Rat) / 4223330098795527712)
def q11EdgeS004G015082P07AtanDown : Rat := ((-4688008623 : Rat) / 274877906944)
def q11EdgeS004G015082P07AtanUp : Rat := ((-18752034491 : Rat) / 1099511627776)
def q11EdgeS004G015082P07AtanIndex : Nat := 3
theorem q11EdgeS004G015082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P07AtanArgument = q11EdgeS004G015082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P07AtanArgument = N3.frac (684376220353178803) (495275072460937500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (495275072460937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495275072460937499 rfl
  have hInt5 : (0 : Int) * 495275072460937500 ≤ (684376220353178803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684376220353178803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P07AtanMagnitude = N3.frac (684376220353178803) (495275072460937500) := rfl
  have hInt8 : (495275072460937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (495275072460937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (684376220353178803 : Int) * 495275072460937500 = (684376220353178803 : Int) * 495275072460937500 := rfl
  have hBridge11 : q11EdgeS004G015082P07AtanArgument = q11EdgeS004G015082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P07AtanMagnitude = q11EdgeS004G015082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P07AtanMagnitude = N3.frac (684376220353178803) (495275072460937500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (495275072460937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495275072460937499 rfl
  have hInt5 : (1 : Int) * 495275072460937500 < (684376220353178803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189101147892241302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (495275072460937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 495275072460937500 * (684376220353178803 : Int) = (495275072460937500 : Int) * 1 * (684376220353178803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P07AtanMagnitude) = N3.frac (495275072460937500) (684376220353178803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P07AtanReduced = N3.frac (495275072460937500) (684376220353178803) := rfl
  have hInt14 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (495275072460937500 : Int) * 684376220353178803 = (495275072460937500 : Int) * 684376220353178803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P07AtanMagnitude) = q11EdgeS004G015082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P07AtanIndex_exact : atIdx q11EdgeS004G015082P07AtanReduced = q11EdgeS004G015082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P07AtanReduced = N3.frac (495275072460937500) (684376220353178803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (684376220353178803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684376220353178802 rfl
  have hInt12 : (1 : Int) * 684376220353178803 ≤ (495275072460937500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3277824359334321197 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (684376220353178803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684376220353178802 rfl
  have hInt24 : (3 : Int) * 684376220353178803 ≤ (495275072460937500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1909071918627963591 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (684376220353178803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684376220353178802 rfl
  have hInt36 : (5 : Int) * 684376220353178803 ≤ (495275072460937500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540319477921605985 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G015082P07AtanIndex]
theorem q11EdgeS004G015082P07AtanRatio_exact : (q11EdgeS004G015082P07AtanReduced - (q11EdgeS004G015082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P07AtanReduced * ((q11EdgeS004G015082P07AtanIndex : Rat) / 4)) = q11EdgeS004G015082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P07AtanReduced = N3.frac (495275072460937500) (684376220353178803) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G015082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G015082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2737504881412715212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((495275072460937500 : Int) * 4 - (3 : Int) * 684376220353178803) * (2737504881412715212 : Int) = (-72028371215786409 : Int) * 684376220353178803 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082P07AtanReduced - ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-72028371215786409) (2737504881412715212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (495275072460937500 : Int) * (3 : Int) * (684376220353178803 : Int) = (371456304345703125 : Int) * 684376220353178803 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082P07AtanReduced * ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (371456304345703125) (684376220353178803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 684376220353178803 + (371456304345703125 : Int) * 1) * (684376220353178803 : Int) = (1055832524698881928 : Int) * 1 * 684376220353178803 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P07AtanReduced * ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1055832524698881928) (684376220353178803) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2737504881412715212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (684376220353178803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4223330098795527712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1055832524698881928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-72028371215786409 : Int) * 684376220353178803 * (4223330098795527712 : Int) = (-72028371215786409 : Int) * 2737504881412715212 * (1055832524698881928 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P07AtanReduced - ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P07AtanReduced * ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-72028371215786409) (4223330098795527712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P07AtanRatio = N3.frac (-72028371215786409) (4223330098795527712) := rfl
  have hInt35 : (4223330098795527712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4223330098795527712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-72028371215786409 : Int) * 4223330098795527712 = (-72028371215786409 : Int) * 4223330098795527712 := rfl
  have hBridge38 : ((q11EdgeS004G015082P07AtanReduced - ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P07AtanReduced * ((q11EdgeS004G015082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P07AtanDown_exact : rdn q11EdgeS004G015082P07AtanRatio = q11EdgeS004G015082P07AtanDown := by
  have hBridge1 : q11EdgeS004G015082P07AtanRatio = N3.frac (-72028371215786409) (4223330098795527712) := rfl
  have hInt2 : 0 < (4223330098795527712 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18752034492 : Int) * 4223330098795527712 ≤ (-72028371215786409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2192204603238145920 rfl
  have hInt4 : (-72028371215786409 : Int) * 1099511627776 < ((-18752034492 : Int)+1) * 4223330098795527712 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031125495557381791 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P07AtanRatio) = N3.frac (-18752034492) 1099511627776 := root129_rdn_cert (-18752034492 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18752034492 : Int) * 274877906944 = (-4688008623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P07AtanRatio) = q11EdgeS004G015082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P07AtanUp_exact : rup q11EdgeS004G015082P07AtanRatio = q11EdgeS004G015082P07AtanUp := by
  have hBridge1 : q11EdgeS004G015082P07AtanRatio = N3.frac (-72028371215786409) (4223330098795527712) := rfl
  have hInt2 : 0 < (4223330098795527712 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18752034491 : Int)-1) * 4223330098795527712 < (-72028371215786409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2192204603238145919 rfl
  have hInt4 : (-72028371215786409 : Int) * 1099511627776 ≤ (-18752034491 : Int) * 4223330098795527712 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031125495557381792 rfl
  have hBridge5 : (rup q11EdgeS004G015082P07AtanRatio) = N3.frac (-18752034491) 1099511627776 := root129_rup_cert (-18752034491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P07AtanUp = N3.frac (-18752034491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18752034491 : Int) * 1099511627776 = (-18752034491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P07AtanRatio) = q11EdgeS004G015082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P07AtanH0 : Rat := ((948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G015082P07AtanH1 : Rat := ((12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G015082P07AtanH2 : Rat := ((33207755064373011141444785733326692645114954063077847280312944221619517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G015082P07AtanH3 : Rat := ((62784694784564934167377524639266862464849869511 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G015082P07AtanH4 : Rat := ((830938704161413656405335 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G015082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P07AtanP1 : Rat := ((21977424849322356129 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G015082P07AtanP2 : Rat := ((483007203007611788000528012515903864641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G015082P07AtanP3 : Rat := ((10615254505781175177988775260902227462526936184950812734689 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G015082P07AtanP4 : Rat := ((233295958157236305863985935013476419592945110735272927344910444935519250058881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G015082P07AtanP5 : Rat := ((5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G015082P07AtanP6 : Rat := ((112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G015082P07AtanH6_exact : hsum (-q11EdgeS004G015082P07AtanDown ^ 2) 6 0 = q11EdgeS004G015082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge8 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (-21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P07AtanH5_exact : hsum (-q11EdgeS004G015082P07AtanDown ^ 2) 5 1 = q11EdgeS004G015082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge8 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (-21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21977424849322356129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH6)) = q11EdgeS004G015082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P07AtanDown ^ 2) 5 0 q11EdgeS004G015082P07AtanH6 q11EdgeS004G015082P07AtanH5 q11EdgeS004G015082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e0a65d34a508d4c : q11EdgeS004G015082P07AtanH4 = N3.frac (830938704161413656405335) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanH4_exact : hsum (-q11EdgeS004G015082P07AtanDown ^ 2) 4 2 = q11EdgeS004G015082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge8 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (-21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P07AtanH4 = N3.frac (830938704161413656405335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e0a65d34a508d4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21977424849322356129 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-21977424849322356129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH5) = N3.frac (-21977424849322356129) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-21977424849322356129 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830938704161413656405335 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH5)) = N3.frac (830938704161413656405335) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830938704161413656405335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830938704161413656405335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH5)) = q11EdgeS004G015082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P07AtanDown ^ 2) 4 1 q11EdgeS004G015082P07AtanH5 q11EdgeS004G015082P07AtanH4 q11EdgeS004G015082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33f69e8ab402f4a2 : q11EdgeS004G015082P07AtanH3 = N3.frac (62784694784564934167377524639266862464849869511) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanH3_exact : hsum (-q11EdgeS004G015082P07AtanDown ^ 2) 3 3 = q11EdgeS004G015082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge8 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (-21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P07AtanH3 = N3.frac (62784694784564934167377524639266862464849869511) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_33f69e8ab402f4a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P07AtanH4 = N3.frac (830938704161413656405335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e0a65d34a508d4c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21977424849322356129 : Int) * (830938704161413656405335 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-2029099213900085598151145215846219427283135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH4) = N3.frac (-2029099213900085598151145215846219427283135) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-2029099213900085598151145215846219427283135 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62784694784564934167377524639266862464849869511 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH4)) = N3.frac (62784694784564934167377524639266862464849869511) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62784694784564934167377524639266862464849869511 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62784694784564934167377524639266862464849869511 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH4)) = q11EdgeS004G015082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P07AtanDown ^ 2) 3 2 q11EdgeS004G015082P07AtanH4 q11EdgeS004G015082P07AtanH3 q11EdgeS004G015082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2dcca6508b15775d : q11EdgeS004G015082P07AtanH2 = N3.frac (33207755064373011141444785733326692645114954063077847280312944221619517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanH2_exact : hsum (-q11EdgeS004G015082P07AtanDown ^ 2) 2 4 = q11EdgeS004G015082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge8 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (-21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P07AtanH2 = N3.frac (33207755064373011141444785733326692645114954063077847280312944221619517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2dcca6508b15775d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P07AtanH3 = N3.frac (62784694784564934167377524639266862464849869511) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_33f69e8ab402f4a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21977424849322356129 : Int) * (62784694784564934167377524639266862464849869511 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-1379845911315417116995370776298468961201573098427603281340721082919 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH3) = N3.frac (-1379845911315417116995370776298468961201573098427603281340721082919) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-1379845911315417116995370776298468961201573098427603281340721082919 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33207755064373011141444785733326692645114954063077847280312944221619517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH3)) = N3.frac (33207755064373011141444785733326692645114954063077847280312944221619517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33207755064373011141444785733326692645114954063077847280312944221619517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33207755064373011141444785733326692645114954063077847280312944221619517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH3)) = q11EdgeS004G015082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P07AtanDown ^ 2) 2 3 q11EdgeS004G015082P07AtanH3 q11EdgeS004G015082P07AtanH2 q11EdgeS004G015082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd1775537baa23ff : q11EdgeS004G015082P07AtanH1 = N3.frac (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanH1_exact : hsum (-q11EdgeS004G015082P07AtanDown ^ 2) 1 5 = q11EdgeS004G015082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge8 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (-21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P07AtanH1 = N3.frac (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dd1775537baa23ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P07AtanH2 = N3.frac (33207755064373011141444785733326692645114954063077847280312944221619517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2dcca6508b15775d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21977424849322356129 : Int) * (33207755064373011141444785733326692645114954063077847280312944221619517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-729820941341961733040273917420724754969964548820832621591563365507506594547052118610969693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH2) = N3.frac (-729820941341961733040273917420724754969964548820832621591563365507506594547052118610969693) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-729820941341961733040273917420724754969964548820832621591563365507506594547052118610969693 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH2)) = N3.frac (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH2)) = q11EdgeS004G015082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P07AtanDown ^ 2) 1 4 q11EdgeS004G015082P07AtanH2 q11EdgeS004G015082P07AtanH1 q11EdgeS004G015082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_711f8a1d51795571 : q11EdgeS004G015082P07AtanH0 = N3.frac (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanH0_exact : hsum (-q11EdgeS004G015082P07AtanDown ^ 2) 0 6 = q11EdgeS004G015082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge8 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (-21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P07AtanH0 = N3.frac (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_711f8a1d51795571
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P07AtanH1 = N3.frac (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dd1775537baa23ff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21977424849322356129 : Int) * (12545952151396408406214504618849507297812135411335704806053850477926466286758512953733894927081 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-91909240190169566908744835997619600910309405242974041741972873215492620390325492623509389299182342300185189476483 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH1) = N3.frac (-91909240190169566908744835997619600910309405242974041741972873215492620390325492623509389299182342300185189476483) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-91909240190169566908744835997619600910309405242974041741972873215492620390325492623509389299182342300185189476483 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH1)) = N3.frac (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P07AtanDown ^ 2)) * q11EdgeS004G015082P07AtanH1)) = q11EdgeS004G015082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P07AtanDown ^ 2) 0 5 q11EdgeS004G015082P07AtanH1 q11EdgeS004G015082P07AtanH0 q11EdgeS004G015082P07AtanH1_exact hBridge33
theorem q11EdgeS004G015082P07AtanP0_exact : (q11EdgeS004G015082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7993d4627e9979c7 : q11EdgeS004G015082P07AtanP1 = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanP1_exact : (q11EdgeS004G015082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P07AtanP1 = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7993d4627e9979c7
  have hBridge2 : q11EdgeS004G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge10 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21977424849322356129 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07AtanP0 * (q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21977424849322356129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (21977424849322356129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P07AtanP0 * (q11EdgeS004G015082P07AtanDown ^ 2)) = q11EdgeS004G015082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07AtanDown ^ 2) 0 q11EdgeS004G015082P07AtanP0 q11EdgeS004G015082P07AtanP1 q11EdgeS004G015082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03145d9dde259010 : q11EdgeS004G015082P07AtanP2 = N3.frac (483007203007611788000528012515903864641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanP2_exact : (q11EdgeS004G015082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P07AtanP2 = N3.frac (483007203007611788000528012515903864641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03145d9dde259010
  have hBridge2 : q11EdgeS004G015082P07AtanP1 = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7993d4627e9979c7
  have hBridge3 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge10 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21977424849322356129 : Int) * (21977424849322356129 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (483007203007611788000528012515903864641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07AtanP1 * (q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (483007203007611788000528012515903864641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483007203007611788000528012515903864641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (483007203007611788000528012515903864641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P07AtanP1 * (q11EdgeS004G015082P07AtanDown ^ 2)) = q11EdgeS004G015082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07AtanDown ^ 2) 1 q11EdgeS004G015082P07AtanP1 q11EdgeS004G015082P07AtanP2 q11EdgeS004G015082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6dfc21c52427d93a : q11EdgeS004G015082P07AtanP3 = N3.frac (10615254505781175177988775260902227462526936184950812734689) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanP3_exact : (q11EdgeS004G015082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P07AtanP3 = N3.frac (10615254505781175177988775260902227462526936184950812734689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dfc21c52427d93a
  have hBridge2 : q11EdgeS004G015082P07AtanP2 = N3.frac (483007203007611788000528012515903864641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03145d9dde259010
  have hBridge3 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge10 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483007203007611788000528012515903864641 : Int) * (21977424849322356129 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10615254505781175177988775260902227462526936184950812734689 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07AtanP2 * (q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (10615254505781175177988775260902227462526936184950812734689) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10615254505781175177988775260902227462526936184950812734689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10615254505781175177988775260902227462526936184950812734689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P07AtanP2 * (q11EdgeS004G015082P07AtanDown ^ 2)) = q11EdgeS004G015082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07AtanDown ^ 2) 2 q11EdgeS004G015082P07AtanP2 q11EdgeS004G015082P07AtanP3 q11EdgeS004G015082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f17015d82eeef63f : q11EdgeS004G015082P07AtanP4 = N3.frac (233295958157236305863985935013476419592945110735272927344910444935519250058881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanP4_exact : (q11EdgeS004G015082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P07AtanP4 = N3.frac (233295958157236305863985935013476419592945110735272927344910444935519250058881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f17015d82eeef63f
  have hBridge2 : q11EdgeS004G015082P07AtanP3 = N3.frac (10615254505781175177988775260902227462526936184950812734689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dfc21c52427d93a
  have hBridge3 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge10 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10615254505781175177988775260902227462526936184950812734689 : Int) * (21977424849322356129 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (233295958157236305863985935013476419592945110735272927344910444935519250058881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07AtanP3 * (q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (233295958157236305863985935013476419592945110735272927344910444935519250058881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233295958157236305863985935013476419592945110735272927344910444935519250058881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (233295958157236305863985935013476419592945110735272927344910444935519250058881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P07AtanP3 * (q11EdgeS004G015082P07AtanDown ^ 2)) = q11EdgeS004G015082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07AtanDown ^ 2) 3 q11EdgeS004G015082P07AtanP3 q11EdgeS004G015082P07AtanP4 q11EdgeS004G015082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e87d9e8d77317fec : q11EdgeS004G015082P07AtanP5 = N3.frac (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanP5_exact : (q11EdgeS004G015082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P07AtanP5 = N3.frac (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e87d9e8d77317fec
  have hBridge2 : q11EdgeS004G015082P07AtanP4 = N3.frac (233295958157236305863985935013476419592945110735272927344910444935519250058881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f17015d82eeef63f
  have hBridge3 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge10 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233295958157236305863985935013476419592945110735272927344910444935519250058881 : Int) * (21977424849322356129 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07AtanP4 * (q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P07AtanP4 * (q11EdgeS004G015082P07AtanDown ^ 2)) = q11EdgeS004G015082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07AtanDown ^ 2) 4 q11EdgeS004G015082P07AtanP4 q11EdgeS004G015082P07AtanP5 q11EdgeS004G015082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03510509db902726 : q11EdgeS004G015082P07AtanP6 = N3.frac (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanP6_exact : (q11EdgeS004G015082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P07AtanP6 = N3.frac (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_03510509db902726
  have hBridge2 : q11EdgeS004G015082P07AtanP5 = N3.frac (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e87d9e8d77317fec
  have hBridge3 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4688008623 : Int) * (-4688008623 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21977424849322356129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P07AtanDown ^ 2) = (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanDown) := pow_two q11EdgeS004G015082P07AtanDown
  have hBridge10 : (q11EdgeS004G015082P07AtanDown ^ 2) = N3.frac (21977424849322356129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5127244388051313819643041571248250320358932163219205435833105330822930547842977642587932901231649 : Int) * (21977424849322356129 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P07AtanP5 * (q11EdgeS004G015082P07AtanDown ^ 2)) = N3.frac (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P07AtanP5 * (q11EdgeS004G015082P07AtanDown ^ 2)) = q11EdgeS004G015082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P07AtanDown ^ 2) 5 q11EdgeS004G015082P07AtanP5 q11EdgeS004G015082P07AtanP6 q11EdgeS004G015082P07AtanP5_exact hBridge19
def q11EdgeS004G015082P07AtanSeries : QI := ⟨((-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983 : Rat) / (5005 * 2 ^ 494)), ((-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G015082P07AtanShifted : QI := ⟨((15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009 : Rat) / (477313995361328125 * 2 ^ 494)), ((15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G015082P07AtanPositive : QI := ⟨((23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009 : Rat) / (477313995361328125 * 2 ^ 494)), ((23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G015082P07AtanValue : QI := ⟨((519161045627 : Rat) / 549755813888), ((129790261407 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c38a24491747e546 : q11EdgeS004G015082P07AtanSeries.lo = N3.frac (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f3875558bfb12fc : q11EdgeS004G015082P07AtanSeries.hi = N3.frac (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanSeries_exact : atser q11EdgeS004G015082P07AtanRatio = q11EdgeS004G015082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P07AtanRatio q11EdgeS004G015082P07AtanDown q11EdgeS004G015082P07AtanUp q11EdgeS004G015082P07AtanH0 q11EdgeS004G015082P07AtanP6 q11EdgeS004G015082P07AtanSeries
    q11EdgeS004G015082P07AtanDown_exact q11EdgeS004G015082P07AtanUp_exact q11EdgeS004G015082P07AtanH0_exact q11EdgeS004G015082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P07AtanDown = N3.frac (-4688008623) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G015082P07AtanUp = N3.frac (-18752034491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P07AtanH0 = N3.frac (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_711f8a1d51795571
  have hBridge7 : q11EdgeS004G015082P07AtanP6 = N3.frac (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_03510509db902726
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4688008623 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4688008622 rfl
  have hBridge11 : q11EdgeS004G015082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-4688008623 : Int) * (948018864860551986478555657573708087583820916790331836405763837166447187506261304844532272368869100264609300827281277 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-4444320613232939405151248327290978772677791693200841132101646195537872301303450863602398967267042978798739984004295660222451571 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanH0) = N3.frac (-4444320613232939405151248327290978772677791693200841132101646195537872301303450863602398967267042978798739984004295660222451571) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082P07AtanDown) = N3.frac (4688008623) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4688008623) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4688008623 : Int) * (112683628222507541680289281514155635581122269994333004642223303357213157165658784468201988783771297029998774703926721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (528261820778041518079728060872836116168346817750767286896241876030160130041662621062629392724069122936528545491442740008115183 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082P07AtanDown) * q11EdgeS004G015082P07AtanP6) = N3.frac (528261820778041518079728060872836116168346817750767286896241876030160130041662621062629392724069122936528545491442740008115183) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (528261820778041518079728060872836116168346817750767286896241876030160130041662621062629392724069122936528545491442740008115183 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (528261820778041518079728060872836116168346817750767286896241876030160130041662621062629392724069122936528545491442740008115183 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082P07AtanDown) * q11EdgeS004G015082P07AtanP6) / (13 : Rat)) = N3.frac (528261820778041518079728060872836116168346817750767286896241876030160130041662621062629392724069122936528545491442740008115183) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-4444320613232939405151248327290978772677791693200841132101646195537872301303450863602398967267042978798739984004295660222451571 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (528261820778041518079728060872836116168346817750767286896241876030160130041662621062629392724069122936528545491442740008115183 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanH0) - (((-q11EdgeS004G015082P07AtanDown) * q11EdgeS004G015082P07AtanP6) / (13 : Rat))) = N3.frac (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-4444320613232939405151248327290978772677791693200841132101646195537872301303450863602398967267042978798739984004295660222451571 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (528261820778041518079728060872836116168346817750767286896241876030160130041662621062629392724069122936528545491442740008115183 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-4365443826236043377767364903099704236321426450244479901378474798895270502619921189572057656904006884047650041619435342316113863576736399819832506269073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanH0) + (((-q11EdgeS004G015082P07AtanDown) * q11EdgeS004G015082P07AtanP6) / (13 : Rat))) = N3.frac (-4365443826236043377767364903099704236321426450244479901378474798895270502619921189572057656904006884047650041619435342316113863576736399819832506269073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18752034491 : Int) * 274877906944 - (-4688008623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G015082P07AtanUp - q11EdgeS004G015082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-4365443826236043377767364903099704236321426450244479901378474798895270502619921189572057656904006884047650041619435342316113863576736399819832506269073 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanH0) + (((-q11EdgeS004G015082P07AtanDown) * q11EdgeS004G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P07AtanUp - q11EdgeS004G015082P07AtanDown)) = N3.frac (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082P07AtanSeries.lo = N3.frac (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c38a24491747e546
  have hBridge53 : q11EdgeS004G015082P07AtanSeries.hi = N3.frac (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f3875558bfb12fc
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanH0) - (((-q11EdgeS004G015082P07AtanDown) * q11EdgeS004G015082P07AtanP6) / (13 : Rat))) = q11EdgeS004G015082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082P07AtanDown * q11EdgeS004G015082P07AtanH0) + (((-q11EdgeS004G015082P07AtanDown) * q11EdgeS004G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P07AtanUp - q11EdgeS004G015082P07AtanDown)) = q11EdgeS004G015082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0584f9b8fe59b909 : q11EdgeS004G015082P07AtanShifted.lo = N3.frac (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0b6edeafce8702b : q11EdgeS004G015082P07AtanShifted.hi = N3.frac (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanShifted_exact : atanS q11EdgeS004G015082P07AtanReduced = q11EdgeS004G015082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P07AtanReduced q11EdgeS004G015082P07AtanRatio q11EdgeS004G015082P07AtanIndex q11EdgeS004G015082P07AtanSeries q11EdgeS004G015082P07AtanShifted
    q11EdgeS004G015082P07AtanIndex_exact q11EdgeS004G015082P07AtanRatio_exact q11EdgeS004G015082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P07AtanSeries.lo = N3.frac (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c38a24491747e546
  have hBridge9 : q11EdgeS004G015082P07AtanSeries.hi = N3.frac (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f3875558bfb12fc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-4365443826236043377767771664701703328290347840851351985187924425944938593430831295816600880204138964265868266251832875540774990556764810729638754959983 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G015082P07AtanSeries.lo) = N3.frac (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-4365443826003222397600996103918944834178740837800321500723113077825903562018378812803574034104161366683017296299011891395194681461066596226154659659153 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G015082P07AtanSeries.hi) = N3.frac (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P07AtanShifted.lo = N3.frac (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0584f9b8fe59b909
  have hBridge21 : q11EdgeS004G015082P07AtanShifted.hi = N3.frac (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0b6edeafce8702b
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G015082P07AtanSeries.lo) = q11EdgeS004G015082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G015082P07AtanSeries.hi) = q11EdgeS004G015082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5b0d180c4f727f66 : q11EdgeS004G015082P07AtanPositive.lo = N3.frac (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec3f581e9c577213 : q11EdgeS004G015082P07AtanPositive.hi = N3.frac (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P07AtanPositive_exact : atanP q11EdgeS004G015082P07AtanMagnitude = q11EdgeS004G015082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P07AtanMagnitude q11EdgeS004G015082P07AtanReduced q11EdgeS004G015082P07AtanShifted q11EdgeS004G015082P07AtanPositive
    q11EdgeS004G015082P07AtanReduced_exact q11EdgeS004G015082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P07AtanMagnitude = N3.frac (684376220353178803) (495275072460937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (495275072460937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495275072460937499 rfl
  have hInt7 : (1 : Int) * 495275072460937500 < (684376220353178803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189101147892241302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P07AtanShifted.lo = N3.frac (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0584f9b8fe59b909
  have hBridge24 : q11EdgeS004G015082P07AtanShifted.hi = N3.frac (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0b6edeafce8702b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (15293503069933831298682148587057547411213686072063875175993920446958334819136565020885428678744946231512023092386497394716723220550663703017958282318800836036864377151 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P07AtanShifted.hi) = N3.frac (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (15293503069911627759747177260642877757913402427524924129582834990765746338899795058261482507041899727264099555953111049074130719452473270404430336937002574048355811009 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P07AtanShifted.lo) = N3.frac (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P07AtanPositive.lo = N3.frac (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b0d180c4f727f66
  have hBridge46 : q11EdgeS004G015082P07AtanPositive.hi = N3.frac (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec3f581e9c577213
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P07AtanShifted.hi) = q11EdgeS004G015082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P07AtanShifted.lo) = q11EdgeS004G015082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P07AtanValue_exact : atanI q11EdgeS004G015082P07AtanArgument = q11EdgeS004G015082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P07AtanArgument q11EdgeS004G015082P07AtanMagnitude q11EdgeS004G015082P07AtanPositive q11EdgeS004G015082P07AtanValue
    q11EdgeS004G015082P07AtanMagnitude_exact q11EdgeS004G015082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P07AtanArgument = N3.frac (684376220353178803) (495275072460937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (495275072460937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495275072460937499 rfl
  have hInt7 : (0 : Int) * 495275072460937500 ≤ (684376220353178803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684376220353178803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P07AtanPositive.lo = N3.frac (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b0d180c4f727f66
  have hBridge10 : q11EdgeS004G015082P07AtanPositive.hi = N3.frac (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec3f581e9c577213
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1038322091254 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20940432739245970847930559681030754935427413736795697373472505969517259112834637962709656221449527176528274590094054112746477140947841158558672860186115145920082345984 rfl
  have hInt13 : (23054424954829198068004739663759311822379977855404991857540298961528311518810852696307482674134338507132399375821863764730822942749565898390258028517764234882803171009 : Int) * 1099511627776 < ((1038322091254 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3472616470647062149045837405086115939997170175763959829730744941303030813404310363387425100164187379182559457191321117865580856356593010125674531813884854079917654015 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P07AtanPositive.lo) = N3.frac (1038322091254) 1099511627776 := root129_rdn_cert (1038322091254 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1038322091256 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20940432900343211747758816027154314821575187635335584823751612021746766731368282983469032121483480557323206143364943381703574683619232501627739474382676137781164507135 rfl
  have hInt17 : (23054424954851401607061776236223446640665143485374527258328507337283698285063638913485530295468579753010808318863318683151969614084183207156846263886084667714733474111 : Int) * 1099511627776 ≤ (1038322091256 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3472616309549821249217581058962556053849396277224072379451638889073523194870665342628049200130233998387627903920431848908483313685201667056607917617323862218835492864 rfl
  have hBridge18 : (rup q11EdgeS004G015082P07AtanPositive.hi) = N3.frac (1038322091256) 1099511627776 := root129_rup_cert (1038322091256 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P07AtanValue.lo = N3.frac (519161045627) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G015082P07AtanValue.hi = N3.frac (129790261407) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038322091254 : Int) * 549755813888 = (519161045627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P07AtanPositive.lo) = q11EdgeS004G015082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1038322091256 : Int) * 137438953472 = (129790261407 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P07AtanPositive.hi) = q11EdgeS004G015082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P07 : EV := ⟨⟨((-120286773075 : Rat) / 1099511627776), ((-120286773055 : Rat) / 1099511627776)⟩, ⟨((28418004699 : Rat) / 137438953472), ((454688075219 : Rat) / 2199023255552)⟩, ⟨((519161045627 : Rat) / 549755813888), ((129790261407 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G015082P07AtU_exact : edge q11EdgeS004G015082P07U q11EdgeS004G015082Y = q11EdgeS004G015082P07 := by
  refine q11Edge082_exact q11EdgeS004G015082P07U q11EdgeS004G015082Y q11EdgeS004G015082P07LogArgument q11EdgeS004G015082P07AtanArgument q11EdgeS004G015082P07LogValue q11EdgeS004G015082P07AtanValue q11EdgeS004G015082P07
    q11EdgeS004G015082P07LogArgument_exact q11EdgeS004G015082P07AtanArgument_exact q11EdgeS004G015082P07LogValue_exact q11EdgeS004G015082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P07U = N3.frac (684376220353178803) (686989165883250625) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (686989165883250625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686989165883250624 rfl
  have hInt18 : (0 : Int) * 686989165883250625 ≤ (684376220353178803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684376220353178803 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P07LogValue.lo = N3.frac (28418004699) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G015082P07LogValue.hi = N3.frac (454688075219) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (28418004699 : Int) * (137438953472 : Int) = (28418004699 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.lo) = N3.frac (28418004699) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (454688075219 : Int) * (2199023255552 : Int) = (454688075219 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.hi) = N3.frac (454688075219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P07AtanValue.lo = N3.frac (519161045627) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G015082P07AtanValue.hi = N3.frac (129790261407) (137438953472) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((28418004699 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-109020948773 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.lo) - (1 : Rat)) = N3.frac (-109020948773) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94419072005596172433489920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (684376220353178803 : Int) * (-109020948773 : Int) * (94419072005596172433489920000 : Int) = (-74611344860583266249572458719 : Int) * 686989165883250625 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.lo) - (1 : Rat))) = N3.frac (-74611344860583266249572458719) (94419072005596172433489920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (519161045627 : Int) * (151070515208953875893583872 : Int) = (102851009796723401845078125 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.lo) = N3.frac (102851009796723401845078125) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94419072005596172433489920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (47209536002798086216744960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-74611344860583266249572458719 : Int) * 151070515208953875893583872 + (102851009796723401845078125 : Int) * 94419072005596172433489920000) * (47209536002798086216744960000 : Int) = (-5164731868815570048199315297 : Int) * 94419072005596172433489920000 * 151070515208953875893583872 := rfl
  have hBridge57 : ((q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.lo)) = N3.frac (-5164731868815570048199315297) (47209536002798086216744960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((454688075219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1744335180333 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1744335180333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (686989165883250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (684376220353178803 : Int) * (-1744335180333 : Int) * (1510705152089538758935838720000 : Int) = (-1193781517745379092280798081399 : Int) * 686989165883250625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1193781517745379092280798081399) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37767628802238468973395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (129790261407 : Int) * (37767628802238468973395968 : Int) = (25712752449230377968515625 : Int) * 1099182665413201 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.hi) = N3.frac (25712752449230377968515625) (37767628802238468973395968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37767628802238468973395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1193781517745379092280798081399 : Int) * 37767628802238468973395968 + (25712752449230377968515625 : Int) * 1510705152089538758935838720000) * (1510705152089538758935838720000 : Int) = (-165271419776163973540173081399 : Int) * 1510705152089538758935838720000 * 37767628802238468973395968 := rfl
  have hBridge77 : ((q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.hi)) = N3.frac (-165271419776163973540173081399) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (47209536002798086216744960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-120286773075 : Int) * 47209536002798086216744960000 ≤ (-5164731868815570048199315297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36626044968906328776825110528 rfl
  have hInt80 : (-5164731868815570048199315297 : Int) * 1099511627776 < ((-120286773075 : Int)+1) * 47209536002798086216744960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10583491033891757439919849471 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.lo))) = N3.frac (-120286773075) 1099511627776 := root129_rdn_cert (-120286773075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1510705152089538758935838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-120286773055 : Int)-1) * 1510705152089538758935838720000 < (-165271419776163973540173081399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983664775587226119865290981375 rfl
  have hInt84 : (-165271419776163973540173081399 : Int) * 1099511627776 ≤ (-120286773055 : Int) * 1510705152089538758935838720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527040376502312639070547738624 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.hi))) = N3.frac (-120286773055) 1099511627776 := root129_rup_cert (-120286773055 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P07.g.lo = N3.frac (-120286773075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-120286773075 : Int) * 1099511627776 = (-120286773075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.lo))) = q11EdgeS004G015082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P07.g.hi = N3.frac (-120286773055) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-120286773055 : Int) * 1099511627776 = (-120286773055 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P07AtanValue.hi))) = q11EdgeS004G015082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P07.l.lo = N3.frac (28418004699) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28418004699 : Int) * 137438953472 = (28418004699 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.lo) = q11EdgeS004G015082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P07.l.hi = N3.frac (454688075219) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (454688075219 : Int) * 2199023255552 = (454688075219 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P07LogValue.hi) = q11EdgeS004G015082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P07.a.lo = N3.frac (519161045627) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (519161045627 : Int) * 549755813888 = (519161045627 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G015082P07AtanValue.lo = q11EdgeS004G015082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P07.a.hi = N3.frac (129790261407) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (129790261407 : Int) * 137438953472 = (129790261407 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G015082P07AtanValue.hi = q11EdgeS004G015082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P07_exact : edge (q11EdgeS004G015082X - pinnedEdge 7) q11EdgeS004G015082Y = q11EdgeS004G015082P07 := by
  rw [q11EdgeS004G015082P07U_exact]
  exact q11EdgeS004G015082P07AtU_exact

end Li2Lean.P0.Q11Data
end
