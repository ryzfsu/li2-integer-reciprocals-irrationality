/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G029.Coordinates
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
def q11EdgeS003G029082P07U : Rat := ((774180507120519322163 : Rat) / 645933573462578950625)
def q11EdgeS003G029082P07LogArgument : Rat := ((667966552977328390743271822796628982998569 : Rat) / 417230181326136877957572951811326187890625)
def q11EdgeS003G029082P07AtanArgument : Rat := ((774180507120519322163 : Rat) / 261937197381250000000)
theorem q11EdgeS003G029082P07U_exact : q11EdgeS003G029082X - pinnedEdge 7 = q11EdgeS003G029082P07U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (36 : Int) * 5167468587700631605000) * (645933573462578950625 : Int) = (774180507120519322163 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 7) = N3.frac (774180507120519322163) (645933573462578950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P07U = N3.frac (774180507120519322163) (645933573462578950625) := rfl
  have hInt9 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (774180507120519322163 : Int) * 645933573462578950625 = (774180507120519322163 : Int) * 645933573462578950625 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 7) = q11EdgeS003G029082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P07LogArgument_exact : q11EdgeS003G029082P07U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P07LogArgument := by
  have hBridge1 : q11EdgeS003G029082P07U = N3.frac (774180507120519322163) (645933573462578950625) := rfl
  have hInt2 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (774180507120519322163 : Int) * (774180507120519322163 : Int) * (417230181326136877957572951811326187890625 : Int) = (599355457605384468885420260296628982998569 : Int) * 645933573462578950625 * 645933573462578950625 := rfl
  have hBridge6 : (q11EdgeS003G029082P07U * q11EdgeS003G029082P07U) = N3.frac (599355457605384468885420260296628982998569) (417230181326136877957572951811326187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07U ^ 2) = (q11EdgeS003G029082P07U * q11EdgeS003G029082P07U) := pow_two q11EdgeS003G029082P07U
  have hBridge8 : (q11EdgeS003G029082P07U ^ 2) = N3.frac (599355457605384468885420260296628982998569) (417230181326136877957572951811326187890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt10 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419099515810000000 : Int) * (419099515810000000 : Int) * (1068109264194910407571386756636995041 : Int) = (175644404152176439956100000000000000 : Int) * 1033493717540126321 * 1033493717540126321 := rfl
  have hBridge14 : (q11EdgeS003G029082Y * q11EdgeS003G029082Y) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G029082Y ^ 2) = (q11EdgeS003G029082Y * q11EdgeS003G029082Y) := pow_two q11EdgeS003G029082Y
  have hBridge16 : (q11EdgeS003G029082Y ^ 2) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := hBridge15.trans hBridge14
  have hInt17 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((599355457605384468885420260296628982998569 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 417230181326136877957572951811326187890625) * (417230181326136877957572951811326187890625 : Int) = (667966552977328390743271822796628982998569 : Int) * 417230181326136877957572951811326187890625 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P07U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (667966552977328390743271822796628982998569) (417230181326136877957572951811326187890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P07LogArgument = N3.frac (667966552977328390743271822796628982998569) (417230181326136877957572951811326187890625) := rfl
  have hInt23 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (667966552977328390743271822796628982998569 : Int) * 417230181326136877957572951811326187890625 = (667966552977328390743271822796628982998569 : Int) * 417230181326136877957572951811326187890625 := rfl
  have hBridge26 : ((q11EdgeS003G029082P07U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P07AtanArgument_exact : q11EdgeS003G029082P07U / q11EdgeS003G029082Y = q11EdgeS003G029082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P07U = N3.frac (774180507120519322163) (645933573462578950625) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261937197381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (774180507120519322163 : Int) * 1033493717540126321 * (261937197381250000000 : Int) = (774180507120519322163 : Int) * 645933573462578950625 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P07U / q11EdgeS003G029082Y) = N3.frac (774180507120519322163) (261937197381250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P07AtanArgument = N3.frac (774180507120519322163) (261937197381250000000) := rfl
  have hInt10 : (261937197381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261937197381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (774180507120519322163 : Int) * 261937197381250000000 = (774180507120519322163 : Int) * 261937197381250000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P07U / q11EdgeS003G029082Y) = q11EdgeS003G029082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P07LogK : Int := 1
def q11EdgeS003G029082P07LogDown : Rat := ((27504189565 : Rat) / 34359738368)
def q11EdgeS003G029082P07LogUp : Rat := ((880134066081 : Rat) / 1099511627776)
def q11EdgeS003G029082P07LogY : Rat := ((-6855548803 : Rat) / 61863927933)
theorem q11EdgeS003G029082P07LogK_exact : logRed q11EdgeS003G029082P07LogArgument = q11EdgeS003G029082P07LogK := by
  have hBridge1 : q11EdgeS003G029082P07LogArgument = N3.frac (667966552977328390743271822796628982998569) (417230181326136877957572951811326187890625) := rfl
  have hInt2 : (417230181326136877957572951811326187890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (45877338522341952333111744678734711422279 : Int) * 667966552977328390743271822796628982998569 + (-73447533385866937229956836852595858858462 : Int) * 417230181326136877957572951811326187890625 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P07LogArgument.num = (667966552977328390743271822796628982998569 : Int) ∧ q11EdgeS003G029082P07LogArgument.den = (417230181326136877957572951811326187890625 : Nat) := N3.canonical hInt2 (45877338522341952333111744678734711422279) (-73447533385866937229956836852595858858462) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 667966552977328390743271822796628982998569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (667966552977328390743271822796628982998569 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 667966552977328390743271822796628982998569 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 417230181326136877957572951811326187890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (417230181326136877957572951811326187890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 417230181326136877957572951811326187890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (667966552977328390743271822796628982998569 : Int) * 1 * (417230181326136877957572951811326187890625 : Int) = (667966552977328390743271822796628982998569 : Int) * 417230181326136877957572951811326187890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P07LogArgument / pow2z (0 : Int)) = N3.frac (667966552977328390743271822796628982998569) (417230181326136877957572951811326187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (417230181326136877957572951811326187890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417230181326136877957572951811326187890624 rfl
  have hInt41 : (4 : Int) * 417230181326136877957572951811326187890625 < (667966552977328390743271822796628982998569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334978933627437660399523661144582197433206 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G029082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 667966552977328390743271822796628982998569 : Int) - (Nat.log2 417230181326136877957572951811326187890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G029082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G029082P07LogDown_exact : rdn (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK) = q11EdgeS003G029082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogArgument = N3.frac (667966552977328390743271822796628982998569) (417230181326136877957572951811326187890625) := rfl
  have hInt10 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (834460362652273755915145903622652375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (667966552977328390743271822796628982998569 : Int) * 1 * (834460362652273755915145903622652375781250 : Int) = (667966552977328390743271822796628982998569 : Int) * 417230181326136877957572951811326187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK) = N3.frac (667966552977328390743271822796628982998569) (834460362652273755915145903622652375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (834460362652273755915145903622652375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (880134066080 : Int) * 834460362652273755915145903622652375781250 ≤ (667966552977328390743271822796628982998569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289004178962556791295320211572351543652544 rfl
  have hInt18 : (667966552977328390743271822796628982998569 : Int) * 1099511627776 < ((880134066080 : Int)+1) * 834460362652273755915145903622652375781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545456183689716964619825692050300832128705 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK)) = N3.frac (880134066080) 1099511627776 := root129_rdn_cert (880134066080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P07LogDown = N3.frac (27504189565) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (880134066080 : Int) * 34359738368 = (27504189565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK)) = q11EdgeS003G029082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P07LogUp_exact : rup (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK) = q11EdgeS003G029082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogArgument = N3.frac (667966552977328390743271822796628982998569) (417230181326136877957572951811326187890625) := rfl
  have hInt10 : (417230181326136877957572951811326187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (834460362652273755915145903622652375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (667966552977328390743271822796628982998569 : Int) * 1 * (834460362652273755915145903622652375781250 : Int) = (667966552977328390743271822796628982998569 : Int) * 417230181326136877957572951811326187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK) = N3.frac (667966552977328390743271822796628982998569) (834460362652273755915145903622652375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (834460362652273755915145903622652375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((880134066081 : Int)-1) * 834460362652273755915145903622652375781250 < (667966552977328390743271822796628982998569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289004178962556791295320211572351543652543 rfl
  have hInt18 : (667966552977328390743271822796628982998569 : Int) * 1099511627776 ≤ (880134066081 : Int) * 834460362652273755915145903622652375781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545456183689716964619825692050300832128706 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK)) = N3.frac (880134066081) 1099511627776 := root129_rup_cert (880134066081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P07LogUp = N3.frac (880134066081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (880134066081 : Int) * 1099511627776 = (880134066081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P07LogArgument / pow2z q11EdgeS003G029082P07LogK)) = q11EdgeS003G029082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P07LogY_exact : logCoordinate q11EdgeS003G029082P07LogDown = q11EdgeS003G029082P07LogY := by
  have hBridge1 : q11EdgeS003G029082P07LogDown = N3.frac (27504189565) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((27504189565 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-6855548803 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P07LogDown - (1 : Rat)) = N3.frac (-6855548803) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((27504189565 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (61863927933 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P07LogDown + (1 : Rat)) = N3.frac (61863927933) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6855548803 : Int) * 34359738368 * (61863927933 : Int) = (-6855548803 : Int) * 34359738368 * (61863927933 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P07LogDown - (1 : Rat)) / (q11EdgeS003G029082P07LogDown + (1 : Rat))) = N3.frac (-6855548803) (61863927933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P07LogDown = ((q11EdgeS003G029082P07LogDown - (1 : Rat)) / (q11EdgeS003G029082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P07LogDown = N3.frac (-6855548803) (61863927933) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt23 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6855548803 : Int) * 61863927933 = (-6855548803 : Int) * 61863927933 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P07LogDown = q11EdgeS003G029082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P07LogH0 : Rat := ((105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956 : Rat) / 105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955)
def q11EdgeS003G029082P07LogH1 : Rat := ((9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089 : Rat) / 27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595)
def q11EdgeS003G029082P07LogH2 : Rat := ((1451522318542734914590407884968912315996665490703771181363996763936 : Rat) / 7193900426350221795926424285600187995812513419261011333719664458355)
def q11EdgeS003G029082P07LogH3 : Rat := ((54223942815207067972599825838056000660186317 : Rat) / 375940777652210928364523221620689938242641439)
def q11EdgeS003G029082P07LogH4 : Rat := ((1574873641363200991580 : Rat) / 14032867124097864725793)
def q11EdgeS003G029082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P07LogP1 : Rat := ((46998549390314732809 : Rat) / 3827145579299417652489)
def q11EdgeS003G029082P07LogP2 : Rat := ((2208863644793853343036978929761061030481 : Rat) / 14647043285151075131085320322884023567895121)
def q11EdgeS003G029082P07LogP3 : Rat := ((103813387106314534570764014515352636709303086393533719751129 : Rat) / 56056366958573156851374734692988477889448156513722166236776606169)
def q11EdgeS003G029082P07LogP4 : Rat := ((4879078601291986312834689741337461977213441887323006981166861361814801611091361 : Rat) / 214535876997089199193610295289977385186760559128775689634390000840491943608434455604641)
def q11EdgeS003G029082P07LogP5 : Rat := ((229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049 : Rat) / 821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449)
def q11EdgeS003G029082P07LogP6 : Rat := ((10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641 : Rat) / 3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561)
theorem q11EdgeS003G029082P07LogH6_exact : hsum (q11EdgeS003G029082P07LogY ^ 2) 6 0 = q11EdgeS003G029082P07LogH6 := by
  have hBridge1 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt2 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge6 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge8 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P07LogH5_exact : hsum (q11EdgeS003G029082P07LogY ^ 2) 5 1 = q11EdgeS003G029082P07LogH5 := by
  have hBridge1 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt2 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge6 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge8 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46998549390314732809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827145579299417652489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH6)) = q11EdgeS003G029082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 5 0 q11EdgeS003G029082P07LogH6 q11EdgeS003G029082P07LogH5 q11EdgeS003G029082P07LogH6_exact hBridge32
theorem q11EdgeS003G029082P07LogH4_exact : hsum (q11EdgeS003G029082P07LogY ^ 2) 4 2 = q11EdgeS003G029082P07LogH4 := by
  have hBridge1 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt2 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge6 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge8 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogH4 = N3.frac (1574873641363200991580) (14032867124097864725793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42098601372293594177379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46998549390314732809 : Int) * (1 : Int) * (42098601372293594177379 : Int) = (46998549390314732809 : Int) * 3827145579299417652489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH5) = N3.frac (46998549390314732809) (42098601372293594177379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42098601372293594177379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14032867124097864725793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42098601372293594177379 + (46998549390314732809 : Int) * 9) * (14032867124097864725793 : Int) = (1574873641363200991580 : Int) * 9 * 42098601372293594177379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH5)) = N3.frac (1574873641363200991580) (14032867124097864725793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14032867124097864725793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14032867124097864725793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1574873641363200991580 : Int) * 14032867124097864725793 = (1574873641363200991580 : Int) * 14032867124097864725793 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH5)) = q11EdgeS003G029082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 4 1 q11EdgeS003G029082P07LogH5 q11EdgeS003G029082P07LogH4 q11EdgeS003G029082P07LogH5_exact hBridge32
theorem q11EdgeS003G029082P07LogH3_exact : hsum (q11EdgeS003G029082P07LogY ^ 2) 3 3 = q11EdgeS003G029082P07LogH3 := by
  have hBridge1 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt2 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge6 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge8 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogH3 = N3.frac (54223942815207067972599825838056000660186317) (375940777652210928364523221620689938242641439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P07LogH4 = N3.frac (1574873641363200991580) (14032867124097864725793) := rfl
  have hInt19 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14032867124097864725793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53705825378887275480646174517241419748948777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46998549390314732809 : Int) * (1574873641363200991580 : Int) * (53705825378887275480646174517241419748948777 : Int) = (74016776617113213136235902973511558748220 : Int) * 3827145579299417652489 * 14032867124097864725793 := rfl
  have hBridge23 : ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH4) = N3.frac (74016776617113213136235902973511558748220) (53705825378887275480646174517241419748948777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53705825378887275480646174517241419748948777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (375940777652210928364523221620689938242641439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53705825378887275480646174517241419748948777 + (74016776617113213136235902973511558748220 : Int) * 7) * (375940777652210928364523221620689938242641439 : Int) = (54223942815207067972599825838056000660186317 : Int) * 7 * 53705825378887275480646174517241419748948777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH4)) = N3.frac (54223942815207067972599825838056000660186317) (375940777652210928364523221620689938242641439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (375940777652210928364523221620689938242641439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (375940777652210928364523221620689938242641439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54223942815207067972599825838056000660186317 : Int) * 375940777652210928364523221620689938242641439 = (54223942815207067972599825838056000660186317 : Int) * 375940777652210928364523221620689938242641439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH4)) = q11EdgeS003G029082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 3 2 q11EdgeS003G029082P07LogH4 q11EdgeS003G029082P07LogH3 q11EdgeS003G029082P07LogH4_exact hBridge32
theorem q11EdgeS003G029082P07LogH2_exact : hsum (q11EdgeS003G029082P07LogY ^ 2) 2 4 = q11EdgeS003G029082P07LogH2 := by
  have hBridge1 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt2 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge6 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge8 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogH2 = N3.frac (1451522318542734914590407884968912315996665490703771181363996763936) (7193900426350221795926424285600187995812513419261011333719664458355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P07LogH3 = N3.frac (54223942815207067972599825838056000660186317) (375940777652210928364523221620689938242641439) := rfl
  have hInt19 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (375940777652210928364523221620689938242641439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1438780085270044359185284857120037599162502683852202266743932891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46998549390314732809 : Int) * (54223942815207067972599825838056000660186317 : Int) * (1438780085270044359185284857120037599162502683852202266743932891671 : Int) = (2548446654538111081024605569774943366832561370313782924012774453 : Int) * 3827145579299417652489 * 375940777652210928364523221620689938242641439 := rfl
  have hBridge23 : ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH3) = N3.frac (2548446654538111081024605569774943366832561370313782924012774453) (1438780085270044359185284857120037599162502683852202266743932891671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1438780085270044359185284857120037599162502683852202266743932891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7193900426350221795926424285600187995812513419261011333719664458355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1438780085270044359185284857120037599162502683852202266743932891671 + (2548446654538111081024605569774943366832561370313782924012774453 : Int) * 5) * (7193900426350221795926424285600187995812513419261011333719664458355 : Int) = (1451522318542734914590407884968912315996665490703771181363996763936 : Int) * 5 * 1438780085270044359185284857120037599162502683852202266743932891671 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH3)) = N3.frac (1451522318542734914590407884968912315996665490703771181363996763936) (7193900426350221795926424285600187995812513419261011333719664458355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7193900426350221795926424285600187995812513419261011333719664458355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7193900426350221795926424285600187995812513419261011333719664458355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1451522318542734914590407884968912315996665490703771181363996763936 : Int) * 7193900426350221795926424285600187995812513419261011333719664458355 = (1451522318542734914590407884968912315996665490703771181363996763936 : Int) * 7193900426350221795926424285600187995812513419261011333719664458355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH3)) = q11EdgeS003G029082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 2 3 q11EdgeS003G029082P07LogH3 q11EdgeS003G029082P07LogH2 q11EdgeS003G029082P07LogH3_exact hBridge32
theorem q11EdgeS003G029082P07LogH1_exact : hsum (q11EdgeS003G029082P07LogY ^ 2) 1 5 = q11EdgeS003G029082P07LogH1 := by
  have hBridge1 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt2 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge6 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge8 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogH1 = N3.frac (9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089) (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P07LogH2 = N3.frac (1451522318542734914590407884968912315996665490703771181363996763936) (7193900426350221795926424285600187995812513419261011333719664458355) := rfl
  have hInt19 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7193900426350221795926424285600187995812513419261011333719664458355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46998549390314732809 : Int) * (1451522318542734914590407884968912315996665490703771181363996763936 : Int) * (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) = (68219443379174881405695864348168278256040584791038101891117010768450205952020487176224 : Int) * 3827145579299417652489 * 7193900426350221795926424285600187995812513419261011333719664458355 := rfl
  have hBridge23 : ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH2) = N3.frac (68219443379174881405695864348168278256040584791038101891117010768450205952020487176224) (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 + (68219443379174881405695864348168278256040584791038101891117010768450205952020487176224 : Int) * 3) * (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) = (9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089 : Int) * 3 * 27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH2)) = N3.frac (9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089) (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089 : Int) * 27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 = (9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089 : Int) * 27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH2)) = q11EdgeS003G029082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 1 4 q11EdgeS003G029082P07LogH2 q11EdgeS003G029082P07LogH1 q11EdgeS003G029082P07LogH2_exact hBridge32
theorem q11EdgeS003G029082P07LogH0_exact : hsum (q11EdgeS003G029082P07LogY ^ 2) 0 6 = q11EdgeS003G029082P07LogH0 := by
  have hBridge1 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt2 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge6 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge8 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P07LogH0 = N3.frac (105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956) (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P07LogH1 = N3.frac (9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089) (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595) := rfl
  have hInt19 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46998549390314732809 : Int) * (9245587514921323958021247385086089755689686725299775936251133713389494460312827754708089 : Int) * (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) = (434529201462507095734678399600683964055946824808263220731216009119717183943193506582795121196988149825992001 : Int) * 3827145579299417652489 * 27532104214626447229846654562213764432300938421526213503080050107863132763082421802595595 := rfl
  have hBridge23 : ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH1) = N3.frac (434529201462507095734678399600683964055946824808263220731216009119717183943193506582795121196988149825992001) (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 + (434529201462507095734678399600683964055946824808263220731216009119717183943193506582795121196988149825992001 : Int) * 1) * (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) = (105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956 : Int) * 1 * 105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH1)) = N3.frac (105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956) (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956 : Int) * 105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 = (105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956 : Int) * 105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P07LogY ^ 2) * q11EdgeS003G029082P07LogH1)) = q11EdgeS003G029082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 0 5 q11EdgeS003G029082P07LogH1 q11EdgeS003G029082P07LogH0 q11EdgeS003G029082P07LogH1_exact hBridge32
theorem q11EdgeS003G029082P07LogP0_exact : (q11EdgeS003G029082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P07LogP0 := by
  have hBridge1 : q11EdgeS003G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P07LogP1_exact : (q11EdgeS003G029082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P07LogP1 := by
  have hBridge1 : q11EdgeS003G029082P07LogP1 = N3.frac (46998549390314732809) (3827145579299417652489) := rfl
  have hBridge2 : q11EdgeS003G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt4 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge8 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge10 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46998549390314732809 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 1 * 3827145579299417652489 := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogP0 * (q11EdgeS003G029082P07LogY ^ 2)) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46998549390314732809 : Int) * 3827145579299417652489 = (46998549390314732809 : Int) * 3827145579299417652489 := rfl
  have hBridge19 : (q11EdgeS003G029082P07LogP0 * (q11EdgeS003G029082P07LogY ^ 2)) = q11EdgeS003G029082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 0 q11EdgeS003G029082P07LogP0 q11EdgeS003G029082P07LogP1 q11EdgeS003G029082P07LogP0_exact hBridge19
theorem q11EdgeS003G029082P07LogP2_exact : (q11EdgeS003G029082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P07LogP2 := by
  have hBridge1 : q11EdgeS003G029082P07LogP2 = N3.frac (2208863644793853343036978929761061030481) (14647043285151075131085320322884023567895121) := rfl
  have hBridge2 : q11EdgeS003G029082P07LogP1 = N3.frac (46998549390314732809) (3827145579299417652489) := rfl
  have hBridge3 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt4 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge8 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge10 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge9.trans hBridge8
  have hInt11 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14647043285151075131085320322884023567895121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46998549390314732809 : Int) * (46998549390314732809 : Int) * (14647043285151075131085320322884023567895121 : Int) = (2208863644793853343036978929761061030481 : Int) * 3827145579299417652489 * 3827145579299417652489 := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogP1 * (q11EdgeS003G029082P07LogY ^ 2)) = N3.frac (2208863644793853343036978929761061030481) (14647043285151075131085320322884023567895121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14647043285151075131085320322884023567895121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14647043285151075131085320322884023567895121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2208863644793853343036978929761061030481 : Int) * 14647043285151075131085320322884023567895121 = (2208863644793853343036978929761061030481 : Int) * 14647043285151075131085320322884023567895121 := rfl
  have hBridge19 : (q11EdgeS003G029082P07LogP1 * (q11EdgeS003G029082P07LogY ^ 2)) = q11EdgeS003G029082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 1 q11EdgeS003G029082P07LogP1 q11EdgeS003G029082P07LogP2 q11EdgeS003G029082P07LogP1_exact hBridge19
theorem q11EdgeS003G029082P07LogP3_exact : (q11EdgeS003G029082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P07LogP3 := by
  have hBridge1 : q11EdgeS003G029082P07LogP3 = N3.frac (103813387106314534570764014515352636709303086393533719751129) (56056366958573156851374734692988477889448156513722166236776606169) := rfl
  have hBridge2 : q11EdgeS003G029082P07LogP2 = N3.frac (2208863644793853343036978929761061030481) (14647043285151075131085320322884023567895121) := rfl
  have hBridge3 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt4 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge8 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge10 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge9.trans hBridge8
  have hInt11 : (14647043285151075131085320322884023567895121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56056366958573156851374734692988477889448156513722166236776606169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2208863644793853343036978929761061030481 : Int) * (46998549390314732809 : Int) * (56056366958573156851374734692988477889448156513722166236776606169 : Int) = (103813387106314534570764014515352636709303086393533719751129 : Int) * 14647043285151075131085320322884023567895121 * 3827145579299417652489 := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogP2 * (q11EdgeS003G029082P07LogY ^ 2)) = N3.frac (103813387106314534570764014515352636709303086393533719751129) (56056366958573156851374734692988477889448156513722166236776606169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56056366958573156851374734692988477889448156513722166236776606169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56056366958573156851374734692988477889448156513722166236776606169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103813387106314534570764014515352636709303086393533719751129 : Int) * 56056366958573156851374734692988477889448156513722166236776606169 = (103813387106314534570764014515352636709303086393533719751129 : Int) * 56056366958573156851374734692988477889448156513722166236776606169 := rfl
  have hBridge19 : (q11EdgeS003G029082P07LogP2 * (q11EdgeS003G029082P07LogY ^ 2)) = q11EdgeS003G029082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 2 q11EdgeS003G029082P07LogP2 q11EdgeS003G029082P07LogP3 q11EdgeS003G029082P07LogP2_exact hBridge19
theorem q11EdgeS003G029082P07LogP4_exact : (q11EdgeS003G029082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P07LogP4 := by
  have hBridge1 : q11EdgeS003G029082P07LogP4 = N3.frac (4879078601291986312834689741337461977213441887323006981166861361814801611091361) (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641) := rfl
  have hBridge2 : q11EdgeS003G029082P07LogP3 = N3.frac (103813387106314534570764014515352636709303086393533719751129) (56056366958573156851374734692988477889448156513722166236776606169) := rfl
  have hBridge3 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt4 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge8 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge10 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge9.trans hBridge8
  have hInt11 : (56056366958573156851374734692988477889448156513722166236776606169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103813387106314534570764014515352636709303086393533719751129 : Int) * (46998549390314732809 : Int) * (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 : Int) = (4879078601291986312834689741337461977213441887323006981166861361814801611091361 : Int) * 56056366958573156851374734692988477889448156513722166236776606169 * 3827145579299417652489 := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogP3 * (q11EdgeS003G029082P07LogY ^ 2)) = N3.frac (4879078601291986312834689741337461977213441887323006981166861361814801611091361) (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4879078601291986312834689741337461977213441887323006981166861361814801611091361 : Int) * 214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 = (4879078601291986312834689741337461977213441887323006981166861361814801611091361 : Int) * 214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 := rfl
  have hBridge19 : (q11EdgeS003G029082P07LogP3 * (q11EdgeS003G029082P07LogY ^ 2)) = q11EdgeS003G029082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 3 q11EdgeS003G029082P07LogP3 q11EdgeS003G029082P07LogP4 q11EdgeS003G029082P07LogP3_exact hBridge19
theorem q11EdgeS003G029082P07LogP5_exact : (q11EdgeS003G029082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P07LogP5 := by
  have hBridge1 : q11EdgeS003G029082P07LogP5 = N3.frac (229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049) (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449) := rfl
  have hBridge2 : q11EdgeS003G029082P07LogP4 = N3.frac (4879078601291986312834689741337461977213441887323006981166861361814801611091361) (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641) := rfl
  have hBridge3 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt4 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge8 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge10 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge9.trans hBridge8
  have hInt11 : (214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4879078601291986312834689741337461977213441887323006981166861361814801611091361 : Int) * (46998549390314732809 : Int) * (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 : Int) = (229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049 : Int) * 214535876997089199193610295289977385186760559128775689634390000840491943608434455604641 * 3827145579299417652489 := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogP4 * (q11EdgeS003G029082P07LogY ^ 2)) = N3.frac (229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049) (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049 : Int) * 821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 = (229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049 : Int) * 821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 := rfl
  have hBridge19 : (q11EdgeS003G029082P07LogP4 * (q11EdgeS003G029082P07LogY ^ 2)) = q11EdgeS003G029082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 4 q11EdgeS003G029082P07LogP4 q11EdgeS003G029082P07LogP5 q11EdgeS003G029082P07LogP4_exact hBridge19
theorem q11EdgeS003G029082P07LogP6_exact : (q11EdgeS003G029082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P07LogP6 := by
  have hBridge1 : q11EdgeS003G029082P07LogP6 = N3.frac (10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641) (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561) := rfl
  have hBridge2 : q11EdgeS003G029082P07LogP5 = N3.frac (229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049) (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449) := rfl
  have hBridge3 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hInt4 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge8 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge10 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge9.trans hBridge8
  have hInt11 : (821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229309616622049142648481574595003046048247625938264239045440965022044869926046439609656299603163049 : Int) * (46998549390314732809 : Int) * (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 : Int) = (10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641 : Int) * 821060033250533553227613309376609179151917885403780341723802914117476130901292068569727987549703297313601449 * 3827145579299417652489 := rfl
  have hBridge15 : (q11EdgeS003G029082P07LogP5 * (q11EdgeS003G029082P07LogY ^ 2)) = N3.frac (10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641) (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641 : Int) * 3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 = (10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641 : Int) * 3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 := rfl
  have hBridge19 : (q11EdgeS003G029082P07LogP5 * (q11EdgeS003G029082P07LogY ^ 2)) = q11EdgeS003G029082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07LogY ^ 2) 5 q11EdgeS003G029082P07LogP5 q11EdgeS003G029082P07LogP6 q11EdgeS003G029082P07LogP5_exact hBridge19
def q11EdgeS003G029082P07LogPositive : QI := ⟨((258715107343 : Rat) / 549755813888), ((258715107345 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082P07LogPositive_exact : logPos q11EdgeS003G029082P07LogArgument q11EdgeS003G029082P07LogK = q11EdgeS003G029082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P07LogArgument q11EdgeS003G029082P07LogK q11EdgeS003G029082P07LogDown q11EdgeS003G029082P07LogUp q11EdgeS003G029082P07LogY q11EdgeS003G029082P07LogH0 q11EdgeS003G029082P07LogP6 q11EdgeS003G029082P07LogPositive
    q11EdgeS003G029082P07LogDown_exact q11EdgeS003G029082P07LogUp_exact q11EdgeS003G029082P07LogY_exact q11EdgeS003G029082P07LogH0_exact q11EdgeS003G029082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P07LogDown = N3.frac (27504189565) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G029082P07LogUp = N3.frac (880134066081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P07LogY = N3.frac (-6855548803) (61863927933) := rfl
  have hBridge7 : q11EdgeS003G029082P07LogH0 = N3.frac (105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956) (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955) := rfl
  have hBridge8 : q11EdgeS003G029082P07LogP6 = N3.frac (10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641) (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (27504189565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27504189564 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (61863927933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61863927932 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6855548803 : Int) * 1 < (0 : Int) * 61863927933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6855548802 rfl
  have hBridge16 : q11EdgeS003G029082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082P07LogY) = N3.frac (6855548803) (61863927933) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6855548803) (61863927933))
  have hInt18 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6855548803 : Int) * (105803900135280979759945053102932195288552075451626740408619256654195820649609008973031220190075577971738177956 : Int) * (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 : Int) = (-725343800925157058861958536145578247200595420465565384611101475838421943182029723883080440855702061043682833715656786668 : Int) * 61863927933 * 105369370933818472664210374703331511324496128626818477187888040645076103465665815466448425068878589821912185955 := rfl
  have hBridge22 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0) = N3.frac (-725343800925157058861958536145578247200595420465565384611101475838421943182029723883080440855702061043682833715656786668) (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-725343800925157058861958536145578247200595420465565384611101475838421943182029723883080440855702061043682833715656786668 : Int) * (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 : Int) = (-1450687601850314117723917072291156494401190840931130769222202951676843886364059447766160881711404122087365667431313573336 : Int) * 1 * 6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) = N3.frac (-1450687601850314117723917072291156494401190840931130769222202951676843886364059447766160881711404122087365667431313573336) (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194396027677917247835320140424410170414926845534272012631970493599638738333595012543607955440361003614061710436833343480423370908860198218413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6855548803 : Int) * (10777219342485512853541987310110018212456038716656078254487054813456857371580478168263948136026691949348139201696774641 : Int) * (194396027677917247835320140424410170414926845534272012631970493599638738333595012543607955440361003614061710436833343480423370908860198218413 : Int) = (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723 : Int) * 61863927933 * 3142316276594212355334636498216388972187878316922583057865054389637162749175657205898354663731516790916886742598445336909728856561 := rfl
  have hBridge32 : ((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) = N3.frac (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723) (194396027677917247835320140424410170414926845534272012631970493599638738333595012543607955440361003614061710436833343480423370908860198218413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (61863927933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6855548803 : Int) * (-6855548803 : Int) * (3827145579299417652489 : Int) = (46998549390314732809 : Int) * 61863927933 * 61863927933 := rfl
  have hBridge37 : (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) = N3.frac (46998549390314732809) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082P07LogY ^ 2) = (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogY) := pow_two q11EdgeS003G029082P07LogY
  have hBridge39 : (q11EdgeS003G029082P07LogY ^ 2) = N3.frac (46998549390314732809) (3827145579299417652489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3827145579299417652489 - (46998549390314732809 : Int) * 1) * (3827145579299417652489 : Int) = (3780147029909102919680 : Int) * 1 * 3827145579299417652489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2)) = N3.frac (3780147029909102919680) (3827145579299417652489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (194396027677917247835320140424410170414926845534272012631970493599638738333595012543607955440361003614061710436833343480423370908860198218413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827145579299417652489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (192008783420076905953470268768494658854729113221485513342326637233229632330707535144930289455081833575860766128577513747026219948220937666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3780147029909102919680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723 : Int) * 3827145579299417652489 * (192008783420076905953470268768494658854729113221485513342326637233229632330707535144930289455081833575860766128577513747026219948220937666560 : Int) = (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723 : Int) * 194396027677917247835320140424410170414926845534272012631970493599638738333595012543607955440361003614061710436833343480423370908860198218413 * (3780147029909102919680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))) = N3.frac (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723) (192008783420076905953470268768494658854729113221485513342326637233229632330707535144930289455081833575860766128577513747026219948220937666560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (192008783420076905953470268768494658854729113221485513342326637233229632330707535144930289455081833575860766128577513747026219948220937666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723 : Int) * (96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 : Int) = (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723 : Int) * 1 * 192008783420076905953470268768494658854729113221485513342326637233229632330707535144930289455081833575860766128577513747026219948220937666560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2)))) = N3.frac (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723) (96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G029082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G029082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((880134066081 : Int) * 34359738368 - (27504189565 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS003G029082P07LogUp - q11EdgeS003G029082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (880134066080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27504189565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (880134066080 : Int) = (1 : Int) * 1099511627776 * (27504189565 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082P07LogUp - q11EdgeS003G029082P07LogDown) / q11EdgeS003G029082P07LogDown) = N3.frac (1) (880134066080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1478467632334592175841721069517408873181414171805438452735915106695868168946448020615963228804130118534127899190046855852101893601301220032512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1450687601850314117723917072291156494401190840931130769222202951676843886364059447766160881711404122087365667431313573336 : Int) * 96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 - (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723 : Int) * 6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015) * (1478467632334592175841721069517408873181414171805438452735915106695868168946448020615963228804130118534127899190046855852101893601301220032512 : Int) = (-329028745768763258751702050940898071147624896498087056675786669438181893364493738789052055836320389290093627308354414140854017811251935751883 : Int) * 6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 * 96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) = N3.frac (-329028745768763258751702050940898071147624896498087056675786669438181893364493738789052055836320389290093627308354414140854017811251935751883) (1478467632334592175841721069517408873181414171805438452735915106695868168946448020615963228804130118534127899190046855852101893601301220032512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1478467632334592175841721069517408873181414171805438452735915106695868168946448020615963228804130118534127899190046855852101893601301220032512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-329028745768763258751702050940898071147624896498087056675786669438181893364493738789052055836320389290093627308354414140854017811251935751883 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1478467632334592175841721069517408873181414171805438452735915106695868168946448020615963228804130118534127899190046855852101893601301220032512) * (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 : Int) = (331767523352192468754607984884203732916728803378370469621134378160486202335339902922460931301054906753123219435058584712562502478591557143499577141325249977 : Int) * 1478467632334592175841721069517408873181414171805438452735915106695868168946448020615963228804130118534127899190046855852101893601301220032512 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) + ((q11EdgeS003G029082P07LogK : Rat) * L2.lo)) = N3.frac (331767523352192468754607984884203732916728803378370469621134378160486202335339902922460931301054906753123219435058584712562502478591557143499577141325249977) (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1450687601850314117723917072291156494401190840931130769222202951676843886364059447766160881711404122087365667431313573336 : Int) * 96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 + (73883753163045004687940885414065925154711195914093233440223058005389546845880273324609542231991869169403372334469698959068304723 : Int) * 6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015) * (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 : Int) = (-1645143728832438195771401323982547459384358330016609759208162989241115115889638703730994717089612076946741388689683951364761755416563159832073 : Int) * 6518563169795290905402841128997826871586601878906996523824310246939562896100401547878042147922455641869442776174614781015 * 96004391710038452976735134384247329427364556610742756671163318616614816165353767572465144727540916787930383064288756873513109974110468833280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) = N3.frac (-1645143728832438195771401323982547459384358330016609759208162989241115115889638703730994717089612076946741388689683951364761755416563159832073) (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (880134066080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1645143728832438195771401323982547459384358330016609759208162989241115115889638703730994717089612076946741388689683951364761755416563159832073 : Int) * 880134066080 + (1 : Int) * 7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560) * (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 : Int) = (-1645143728824039091082047063146494029677999514916049425197659678552491786681529771712808835915430886180190426291931967857137729875605871826441 : Int) * 7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 * 880134066080 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) + ((q11EdgeS003G029082P07LogUp - q11EdgeS003G029082P07LogDown) / q11EdgeS003G029082P07LogDown)) = N3.frac (-1645143728824039091082047063146494029677999514916049425197659678552491786681529771712808835915430886180190426291931967857137729875605871826441) (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1645143728824039091082047063146494029677999514916049425197659678552491786681529771712808835915430886180190426291931967857137729875605871826441 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560) * (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 : Int) = (331767523354078569779603362398057691708398036025500758941811252273325412121241782973685714636826782170199094373437944285907972780849480385327971980421939783 : Int) * 7392338161672960879208605347587044365907070859027192263679575533479340844732240103079816144020650592670639495950234279260509468006506100162560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) + ((q11EdgeS003G029082P07LogUp - q11EdgeS003G029082P07LogDown) / q11EdgeS003G029082P07LogDown)) + ((q11EdgeS003G029082P07LogK : Rat) * L2.hi)) = N3.frac (331767523354078569779603362398057691708398036025500758941811252273325412121241782973685714636826782170199094373437944285907972780849480385327971980421939783) (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (517430214686 : Int) * 704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 ≤ (331767523352192468754607984884203732916728803378370469621134378160486202335339902922460931301054906753123219435058584712562502478591557143499577141325249977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287922468475560778381894547321112507204288135810043231984078846438149388574606512146458988459855435982249274723538810773544043086112463826206400061376561152 rfl
  have hInt115 : (331767523352192468754607984884203732916728803378370469621134378160486202335339902922460931301054906753123219435058584712562502478591557143499577141325249977 : Int) * 1099511627776 < ((517430214686 : Int)+1) * 704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417065835822168797653472021014138763653243493659560522410411923279957915496079838016029581183227239252606329061998363380786159780108592173793599938623438847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) + ((q11EdgeS003G029082P07LogK : Rat) * L2.lo))) = N3.frac (517430214686) 1099511627776 := root129_rdn_cert (517430214686 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((517430214690 : Int)-1) * 704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 < (331767523354078569779603362398057691708398036025500758941811252273325412121241782973685714636826782170199094373437944285907972780849480385327971980421939783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246747563725021643408989064485222750654759073532491078727881989938352067703411249646447188759981569874575803256414202342429346303450595818645414109782212607 rfl
  have hInt119 : (331767523354078569779603362398057691708398036025500758941811252273325412121241782973685714636826782170199094373437944285907972780849480385327971980421939783 : Int) * 1099511627776 ≤ (517430214690 : Int) * 704988304297729576035366568335251270857531629469603754394490769718107304070686350162488569643082675234855603785537174154330202866221056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458240740572707932626377503850028520202772555937112675666608779779755236367275100516041380883101105360279800529122971811900856562770460181354585890217787392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) + ((q11EdgeS003G029082P07LogUp - q11EdgeS003G029082P07LogDown) / q11EdgeS003G029082P07LogDown)) + ((q11EdgeS003G029082P07LogK : Rat) * L2.hi))) = N3.frac (517430214690) 1099511627776 := root129_rup_cert (517430214690 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082P07LogPositive.lo = N3.frac (258715107343) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G029082P07LogPositive.hi = N3.frac (258715107345) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (517430214686 : Int) * 549755813888 = (258715107343 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) + ((q11EdgeS003G029082P07LogK : Rat) * L2.lo))) = q11EdgeS003G029082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (517430214690 : Int) * 549755813888 = (258715107345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082P07LogY * q11EdgeS003G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P07LogY) * q11EdgeS003G029082P07LogP6) / ((1 : Rat) - (q11EdgeS003G029082P07LogY ^ 2))))) + ((q11EdgeS003G029082P07LogUp - q11EdgeS003G029082P07LogDown) / q11EdgeS003G029082P07LogDown)) + ((q11EdgeS003G029082P07LogK : Rat) * L2.hi))) = q11EdgeS003G029082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082P07LogValue : QI := ⟨((258715107343 : Rat) / 549755813888), ((258715107345 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082P07LogValue_exact : logI q11EdgeS003G029082P07LogArgument = q11EdgeS003G029082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P07LogArgument q11EdgeS003G029082P07LogK q11EdgeS003G029082P07LogPositive q11EdgeS003G029082P07LogValue q11EdgeS003G029082P07LogK_exact q11EdgeS003G029082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P07LogArgument = N3.frac (667966552977328390743271822796628982998569) (417230181326136877957572951811326187890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417230181326136877957572951811326187890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417230181326136877957572951811326187890624 rfl
  have hInt7 : (0 : Int) * 417230181326136877957572951811326187890625 < (667966552977328390743271822796628982998569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667966552977328390743271822796628982998568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P07LogPositive.lo = N3.frac (258715107343) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G029082P07LogPositive.hi = N3.frac (258715107345) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G029082P07LogValue.lo = N3.frac (258715107343) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G029082P07LogValue.hi = N3.frac (258715107345) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (258715107343 : Int) * 549755813888 = (258715107343 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G029082P07LogPositive.lo = q11EdgeS003G029082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258715107345 : Int) * 549755813888 = (258715107345 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G029082P07LogPositive.hi = q11EdgeS003G029082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P07AtanMagnitude : Rat := ((774180507120519322163 : Rat) / 261937197381250000000)
def q11EdgeS003G029082P07AtanReduced : Rat := ((261937197381250000000 : Rat) / 774180507120519322163)
def q11EdgeS003G029082P07AtanRatio : Rat := ((273568282404480677837 : Rat) / 3358659225863327288652)
def q11EdgeS003G029082P07AtanDown : Rat := ((44778509409 : Rat) / 549755813888)
def q11EdgeS003G029082P07AtanUp : Rat := ((89557018819 : Rat) / 1099511627776)
def q11EdgeS003G029082P07AtanIndex : Nat := 1
theorem q11EdgeS003G029082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P07AtanArgument = q11EdgeS003G029082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P07AtanArgument = N3.frac (774180507120519322163) (261937197381250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (261937197381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261937197381249999999 rfl
  have hInt5 : (0 : Int) * 261937197381250000000 ≤ (774180507120519322163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774180507120519322163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P07AtanMagnitude = N3.frac (774180507120519322163) (261937197381250000000) := rfl
  have hInt8 : (261937197381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (261937197381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (774180507120519322163 : Int) * 261937197381250000000 = (774180507120519322163 : Int) * 261937197381250000000 := rfl
  have hBridge11 : q11EdgeS003G029082P07AtanArgument = q11EdgeS003G029082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P07AtanMagnitude = q11EdgeS003G029082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P07AtanMagnitude = N3.frac (774180507120519322163) (261937197381250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (261937197381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261937197381249999999 rfl
  have hInt5 : (1 : Int) * 261937197381250000000 < (774180507120519322163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512243309739269322162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (261937197381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 261937197381250000000 * (774180507120519322163 : Int) = (261937197381250000000 : Int) * 1 * (774180507120519322163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P07AtanMagnitude) = N3.frac (261937197381250000000) (774180507120519322163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P07AtanReduced = N3.frac (261937197381250000000) (774180507120519322163) := rfl
  have hInt14 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (261937197381250000000 : Int) * 774180507120519322163 = (261937197381250000000 : Int) * 774180507120519322163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P07AtanMagnitude) = q11EdgeS003G029082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P07AtanIndex_exact : atIdx q11EdgeS003G029082P07AtanReduced = q11EdgeS003G029082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P07AtanReduced = N3.frac (261937197381250000000) (774180507120519322163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (774180507120519322163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774180507120519322162 rfl
  have hInt12 : (1 : Int) * 774180507120519322163 ≤ (261937197381250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1321317071929480677837 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (774180507120519322163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774180507120519322162 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (261937197381250000000 : Int) * 8 < (3 : Int) * 774180507120519322163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227043942311557966488 rfl
  have hBridge25 : q11EdgeS003G029082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P07AtanIndex]
theorem q11EdgeS003G029082P07AtanRatio_exact : (q11EdgeS003G029082P07AtanReduced - (q11EdgeS003G029082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P07AtanReduced * ((q11EdgeS003G029082P07AtanIndex : Rat) / 4)) = q11EdgeS003G029082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P07AtanReduced = N3.frac (261937197381250000000) (774180507120519322163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3096722028482077288652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((261937197381250000000 : Int) * 4 - (1 : Int) * 774180507120519322163) * (3096722028482077288652 : Int) = (273568282404480677837 : Int) * 774180507120519322163 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P07AtanReduced - ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (273568282404480677837) (3096722028482077288652) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261937197381250000000 : Int) * (1 : Int) * (774180507120519322163 : Int) = (65484299345312500000 : Int) * 774180507120519322163 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P07AtanReduced * ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (65484299345312500000) (774180507120519322163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 774180507120519322163 + (65484299345312500000 : Int) * 1) * (774180507120519322163 : Int) = (839664806465831822163 : Int) * 1 * 774180507120519322163 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P07AtanReduced * ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (839664806465831822163) (774180507120519322163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3096722028482077288652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (774180507120519322163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3358659225863327288652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (839664806465831822163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (273568282404480677837 : Int) * 774180507120519322163 * (3358659225863327288652 : Int) = (273568282404480677837 : Int) * 3096722028482077288652 * (839664806465831822163 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P07AtanReduced - ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P07AtanReduced * ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (273568282404480677837) (3358659225863327288652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P07AtanRatio = N3.frac (273568282404480677837) (3358659225863327288652) := rfl
  have hInt35 : (3358659225863327288652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3358659225863327288652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (273568282404480677837 : Int) * 3358659225863327288652 = (273568282404480677837 : Int) * 3358659225863327288652 := rfl
  have hBridge38 : ((q11EdgeS003G029082P07AtanReduced - ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P07AtanReduced * ((q11EdgeS003G029082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P07AtanDown_exact : rdn q11EdgeS003G029082P07AtanRatio = q11EdgeS003G029082P07AtanDown := by
  have hBridge1 : q11EdgeS003G029082P07AtanRatio = N3.frac (273568282404480677837) (3358659225863327288652) := rfl
  have hInt2 : 0 < (3358659225863327288652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89557018818 : Int) * 3358659225863327288652 ≤ (273568282404480677837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543695038599634947176 rfl
  have hInt4 : (273568282404480677837 : Int) * 1099511627776 < ((89557018818 : Int)+1) * 3358659225863327288652 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2814964187263692341475 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P07AtanRatio) = N3.frac (89557018818) 1099511627776 := root129_rdn_cert (89557018818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89557018818 : Int) * 549755813888 = (44778509409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P07AtanRatio) = q11EdgeS003G029082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P07AtanUp_exact : rup q11EdgeS003G029082P07AtanRatio = q11EdgeS003G029082P07AtanUp := by
  have hBridge1 : q11EdgeS003G029082P07AtanRatio = N3.frac (273568282404480677837) (3358659225863327288652) := rfl
  have hInt2 : 0 < (3358659225863327288652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89557018819 : Int)-1) * 3358659225863327288652 < (273568282404480677837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543695038599634947175 rfl
  have hInt4 : (273568282404480677837 : Int) * 1099511627776 ≤ (89557018819 : Int) * 3358659225863327288652 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2814964187263692341476 rfl
  have hBridge5 : (rup q11EdgeS003G029082P07AtanRatio) = N3.frac (89557018819) 1099511627776 := root129_rup_cert (89557018819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P07AtanUp = N3.frac (89557018819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89557018819 : Int) * 1099511627776 = (89557018819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P07AtanRatio) = q11EdgeS003G029082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P07AtanH0 : Rat := ((968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G029082P07AtanH1 : Rat := ((3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G029082P07AtanH2 : Rat := ((2115716052086074689762289467382545935870416950835231379439330688763491613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G029082P07AtanH3 : Rat := ((999625777153080098082761739741215361853285802631 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G029082P07AtanH4 : Rat := ((3306499969796203116678455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G029082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P07AtanP1 : Rat := ((2005114904891901529281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G029082P07AtanP2 : Rat := ((4020485781819659315318939345981786500376961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G029082P07AtanP3 : Rat := ((8061535966032568550605911846383472017395883461385396598879295041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G029082P07AtanP4 : Rat := ((16164305921814037206679823634231536656296326238148825902767475121183530441795099595521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G029082P07AtanP5 : Rat := ((32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G029082P07AtanP6 : Rat := ((64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G029082P07AtanH6_exact : hsum (-q11EdgeS003G029082P07AtanDown ^ 2) 6 0 = q11EdgeS003G029082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge8 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (-2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P07AtanH5_exact : hsum (-q11EdgeS003G029082P07AtanDown ^ 2) 5 1 = q11EdgeS003G029082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge8 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (-2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2005114904891901529281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH6)) = q11EdgeS003G029082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P07AtanDown ^ 2) 5 0 q11EdgeS003G029082P07AtanH6 q11EdgeS003G029082P07AtanH5 q11EdgeS003G029082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_212a3b5858065198 : q11EdgeS003G029082P07AtanH4 = N3.frac (3306499969796203116678455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanH4_exact : hsum (-q11EdgeS003G029082P07AtanDown ^ 2) 4 2 = q11EdgeS003G029082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge8 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (-2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P07AtanH4 = N3.frac (3306499969796203116678455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_212a3b5858065198
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2005114904891901529281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2005114904891901529281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH5) = N3.frac (-2005114904891901529281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2005114904891901529281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306499969796203116678455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH5)) = N3.frac (3306499969796203116678455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306499969796203116678455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306499969796203116678455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH5)) = q11EdgeS003G029082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P07AtanDown ^ 2) 4 1 q11EdgeS003G029082P07AtanH5 q11EdgeS003G029082P07AtanH4 q11EdgeS003G029082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0ead73ddd070616 : q11EdgeS003G029082P07AtanH3 = N3.frac (999625777153080098082761739741215361853285802631) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanH3_exact : hsum (-q11EdgeS003G029082P07AtanDown ^ 2) 3 3 = q11EdgeS003G029082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge8 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (-2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P07AtanH3 = N3.frac (999625777153080098082761739741215361853285802631) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0ead73ddd070616
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P07AtanH4 = N3.frac (3306499969796203116678455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_212a3b5858065198
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2005114904891901529281 : Int) * (3306499969796203116678455 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-736656930273665454610226107318459165738260095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH4) = N3.frac (-736656930273665454610226107318459165738260095) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-736656930273665454610226107318459165738260095 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999625777153080098082761739741215361853285802631 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH4)) = N3.frac (999625777153080098082761739741215361853285802631) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999625777153080098082761739741215361853285802631 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999625777153080098082761739741215361853285802631 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH4)) = q11EdgeS003G029082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P07AtanDown ^ 2) 3 2 q11EdgeS003G029082P07AtanH4 q11EdgeS003G029082P07AtanH3 q11EdgeS003G029082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a287c5addeab8884 : q11EdgeS003G029082P07AtanH2 = N3.frac (2115716052086074689762289467382545935870416950835231379439330688763491613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanH2_exact : hsum (-q11EdgeS003G029082P07AtanDown ^ 2) 2 4 = q11EdgeS003G029082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge8 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (-2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P07AtanH2 = N3.frac (2115716052086074689762289467382545935870416950835231379439330688763491613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a287c5addeab8884
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P07AtanH3 = N3.frac (999625777153080098082761739741215361853285802631) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0ead73ddd070616
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2005114904891901529281 : Int) * (999625777153080098082761739741215361853285802631 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2004364545083791353523067639755580696904922518649535910145354433338311 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH3) = N3.frac (-2004364545083791353523067639755580696904922518649535910145354433338311) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2004364545083791353523067639755580696904922518649535910145354433338311 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2115716052086074689762289467382545935870416950835231379439330688763491613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH3)) = N3.frac (2115716052086074689762289467382545935870416950835231379439330688763491613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2115716052086074689762289467382545935870416950835231379439330688763491613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2115716052086074689762289467382545935870416950835231379439330688763491613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH3)) = q11EdgeS003G029082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P07AtanDown ^ 2) 2 3 q11EdgeS003G029082P07AtanH3 q11EdgeS003G029082P07AtanH2 q11EdgeS003G029082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59fe599d64030f23 : q11EdgeS003G029082P07AtanH1 = N3.frac (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanH1_exact : hsum (-q11EdgeS003G029082P07AtanDown ^ 2) 1 5 = q11EdgeS003G029082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge8 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (-2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P07AtanH1 = N3.frac (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59fe599d64030f23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P07AtanH2 = N3.frac (2115716052086074689762289467382545935870416950835231379439330688763491613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a287c5addeab8884
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2005114904891901529281 : Int) * (2115716052086074689762289467382545935870416950835231379439330688763491613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4242253790556839033679472694254338335800692929264013919499328985399680585972533364555917420253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH2) = N3.frac (-4242253790556839033679472694254338335800692929264013919499328985399680585972533364555917420253) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4242253790556839033679472694254338335800692929264013919499328985399680585972533364555917420253 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH2)) = N3.frac (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH2)) = q11EdgeS003G029082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P07AtanDown ^ 2) 1 4 q11EdgeS003G029082P07AtanH2 q11EdgeS003G029082P07AtanH1 q11EdgeS003G029082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ed1a48b4a09d1a4 : q11EdgeS003G029082P07AtanH0 = N3.frac (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanH0_exact : hsum (-q11EdgeS003G029082P07AtanDown ^ 2) 0 6 = q11EdgeS003G029082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge8 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (-2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P07AtanH0 = N3.frac (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ed1a48b4a09d1a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P07AtanH1 = N3.frac (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59fe599d64030f23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2005114904891901529281 : Int) * (3199597491868760661500849694711289969844321519287642788044670056057686092716873852089302573796201 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2138520206866932236821884109357412839664827046657320917960995629182157878333015945720192491505444282076421676509353827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH1) = N3.frac (-2138520206866932236821884109357412839664827046657320917960995629182157878333015945720192491505444282076421676509353827) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2138520206866932236821884109357412839664827046657320917960995629182157878333015945720192491505444282076421676509353827 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH1)) = N3.frac (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P07AtanDown ^ 2)) * q11EdgeS003G029082P07AtanH1)) = q11EdgeS003G029082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P07AtanDown ^ 2) 0 5 q11EdgeS003G029082P07AtanH1 q11EdgeS003G029082P07AtanH0 q11EdgeS003G029082P07AtanH1_exact hBridge33
theorem q11EdgeS003G029082P07AtanP0_exact : (q11EdgeS003G029082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63f62a8f7c52eaff : q11EdgeS003G029082P07AtanP1 = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanP1_exact : (q11EdgeS003G029082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P07AtanP1 = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63f62a8f7c52eaff
  have hBridge2 : q11EdgeS003G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge10 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2005114904891901529281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07AtanP0 * (q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2005114904891901529281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2005114904891901529281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P07AtanP0 * (q11EdgeS003G029082P07AtanDown ^ 2)) = q11EdgeS003G029082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07AtanDown ^ 2) 0 q11EdgeS003G029082P07AtanP0 q11EdgeS003G029082P07AtanP1 q11EdgeS003G029082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_92716971c74c893f : q11EdgeS003G029082P07AtanP2 = N3.frac (4020485781819659315318939345981786500376961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanP2_exact : (q11EdgeS003G029082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P07AtanP2 = N3.frac (4020485781819659315318939345981786500376961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92716971c74c893f
  have hBridge2 : q11EdgeS003G029082P07AtanP1 = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63f62a8f7c52eaff
  have hBridge3 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge10 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2005114904891901529281 : Int) * (2005114904891901529281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4020485781819659315318939345981786500376961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07AtanP1 * (q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (4020485781819659315318939345981786500376961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4020485781819659315318939345981786500376961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4020485781819659315318939345981786500376961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P07AtanP1 * (q11EdgeS003G029082P07AtanDown ^ 2)) = q11EdgeS003G029082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07AtanDown ^ 2) 1 q11EdgeS003G029082P07AtanP1 q11EdgeS003G029082P07AtanP2 q11EdgeS003G029082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_901c814e9024ed37 : q11EdgeS003G029082P07AtanP3 = N3.frac (8061535966032568550605911846383472017395883461385396598879295041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanP3_exact : (q11EdgeS003G029082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P07AtanP3 = N3.frac (8061535966032568550605911846383472017395883461385396598879295041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_901c814e9024ed37
  have hBridge2 : q11EdgeS003G029082P07AtanP2 = N3.frac (4020485781819659315318939345981786500376961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92716971c74c893f
  have hBridge3 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge10 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4020485781819659315318939345981786500376961 : Int) * (2005114904891901529281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8061535966032568550605911846383472017395883461385396598879295041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07AtanP2 * (q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (8061535966032568550605911846383472017395883461385396598879295041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8061535966032568550605911846383472017395883461385396598879295041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8061535966032568550605911846383472017395883461385396598879295041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P07AtanP2 * (q11EdgeS003G029082P07AtanDown ^ 2)) = q11EdgeS003G029082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07AtanDown ^ 2) 2 q11EdgeS003G029082P07AtanP2 q11EdgeS003G029082P07AtanP3 q11EdgeS003G029082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b81f3ff77af58ffd : q11EdgeS003G029082P07AtanP4 = N3.frac (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanP4_exact : (q11EdgeS003G029082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P07AtanP4 = N3.frac (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b81f3ff77af58ffd
  have hBridge2 : q11EdgeS003G029082P07AtanP3 = N3.frac (8061535966032568550605911846383472017395883461385396598879295041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_901c814e9024ed37
  have hBridge3 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge10 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8061535966032568550605911846383472017395883461385396598879295041 : Int) * (2005114904891901529281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07AtanP3 * (q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P07AtanP3 * (q11EdgeS003G029082P07AtanDown ^ 2)) = q11EdgeS003G029082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07AtanDown ^ 2) 3 q11EdgeS003G029082P07AtanP3 q11EdgeS003G029082P07AtanP4 q11EdgeS003G029082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0691c02ac885dc7a : q11EdgeS003G029082P07AtanP5 = N3.frac (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanP5_exact : (q11EdgeS003G029082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P07AtanP5 = N3.frac (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0691c02ac885dc7a
  have hBridge2 : q11EdgeS003G029082P07AtanP4 = N3.frac (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b81f3ff77af58ffd
  have hBridge3 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge10 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16164305921814037206679823634231536656296326238148825902767475121183530441795099595521 : Int) * (2005114904891901529281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07AtanP4 * (q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P07AtanP4 * (q11EdgeS003G029082P07AtanDown ^ 2)) = q11EdgeS003G029082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07AtanDown ^ 2) 4 q11EdgeS003G029082P07AtanP4 q11EdgeS003G029082P07AtanP5 q11EdgeS003G029082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b12a6678ba88203b : q11EdgeS003G029082P07AtanP6 = N3.frac (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanP6_exact : (q11EdgeS003G029082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P07AtanP6 = N3.frac (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b12a6678ba88203b
  have hBridge2 : q11EdgeS003G029082P07AtanP5 = N3.frac (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0691c02ac885dc7a
  have hBridge3 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44778509409 : Int) * (44778509409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2005114904891901529281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P07AtanDown ^ 2) = (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanDown) := pow_two q11EdgeS003G029082P07AtanDown
  have hBridge10 : (q11EdgeS003G029082P07AtanDown ^ 2) = N3.frac (2005114904891901529281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32411290731061753890956106927419466904260563905547766837047342837087239478911770312851195633080884437950401 : Int) * (2005114904891901529281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P07AtanP5 * (q11EdgeS003G029082P07AtanDown ^ 2)) = N3.frac (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P07AtanP5 * (q11EdgeS003G029082P07AtanDown ^ 2)) = q11EdgeS003G029082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P07AtanDown ^ 2) 5 q11EdgeS003G029082P07AtanP5 q11EdgeS003G029082P07AtanP6 q11EdgeS003G029082P07AtanP5_exact hBridge19
def q11EdgeS003G029082P07AtanSeries : QI := ⟨((170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359 : Rat) / (5005 * 2 ^ 507)), ((170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G029082P07AtanShifted : QI := ⟨((65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783 : Rat) / (477313995361328125 * 2 ^ 507)), ((65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G029082P07AtanPositive : QI := ⟨((248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159 : Rat) / (477313995361328125 * 2 ^ 507)), ((248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G029082P07AtanValue : QI := ⟨((1368392185471 : Rat) / 1099511627776), ((1368392185473 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_874bf7144be11308 : q11EdgeS003G029082P07AtanSeries.lo = N3.frac (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b68a3268bbf2a936 : q11EdgeS003G029082P07AtanSeries.hi = N3.frac (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanSeries_exact : atser q11EdgeS003G029082P07AtanRatio = q11EdgeS003G029082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P07AtanRatio q11EdgeS003G029082P07AtanDown q11EdgeS003G029082P07AtanUp q11EdgeS003G029082P07AtanH0 q11EdgeS003G029082P07AtanP6 q11EdgeS003G029082P07AtanSeries
    q11EdgeS003G029082P07AtanDown_exact q11EdgeS003G029082P07AtanUp_exact q11EdgeS003G029082P07AtanH0_exact q11EdgeS003G029082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P07AtanDown = N3.frac (44778509409) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082P07AtanUp = N3.frac (89557018819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P07AtanH0 = N3.frac (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ed1a48b4a09d1a4
  have hBridge7 : q11EdgeS003G029082P07AtanP6 = N3.frac (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b12a6678ba88203b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44778509409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44778509409 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (44778509409 : Int) * (968726912472293035553733663958181231317499948577611284980284953851432426571358253519527328028858877107398892004650592413 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (43378147164892093144348034396631462449077876913739583091234270185537497701353267165133961823372886652086835989146421424122944513917 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanH0) = N3.frac (43378147164892093144348034396631462449077876913739583091234270185537497701353267165133961823372886652086835989146421424122944513917) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44778509409 : Int) * (64988362131636658240141159594180223233279178389338039330738049758198209230378794490174760589813194016570162041652500805127191681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2910081985186991397575478296376169747693112091430762859453065824011788686909467497712367875125272497823329502890791157210768028129405026529 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanP6) = N3.frac (2910081985186991397575478296376169747693112091430762859453065824011788686909467497712367875125272497823329502890791157210768028129405026529) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2910081985186991397575478296376169747693112091430762859453065824011788686909467497712367875125272497823329502890791157210768028129405026529 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2910081985186991397575478296376169747693112091430762859453065824011788686909467497712367875125272497823329502890791157210768028129405026529 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanP6) / (13 : Rat)) = N3.frac (2910081985186991397575478296376169747693112091430762859453065824011788686909467497712367875125272497823329502890791157210768028129405026529) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((43378147164892093144348034396631462449077876913739583091234270185537497701353267165133961823372886652086835989146421424122944513917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2910081985186991397575478296376169747693112091430762859453065824011788686909467497712367875125272497823329502890791157210768028129405026529 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanH0) - ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanP6) / (13 : Rat))) = N3.frac (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((43378147164892093144348034396631462449077876913739583091234270185537497701353267165133961823372886652086835989146421424122944513917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2910081985186991397575478296376169747693112091430762859453065824011788686909467497712367875125272497823329502890791157210768028129405026529 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (170433126872714944147600998527107351935598544267289479403061967754881656212166241822877757115742943743475492051165847233155275610843361204589345279693230689 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanH0) + ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanP6) / (13 : Rat))) = N3.frac (170433126872714944147600998527107351935598544267289479403061967754881656212166241822877757115742943743475492051165847233155275610843361204589345279693230689) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89557018819 : Int) * 549755813888 - (44778509409 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G029082P07AtanUp - q11EdgeS003G029082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((170433126872714944147600998527107351935598544267289479403061967754881656212166241822877757115742943743475492051165847233155275610843361204589345279693230689 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanH0) + ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P07AtanUp - q11EdgeS003G029082P07AtanDown)) = N3.frac (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082P07AtanSeries.lo = N3.frac (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_874bf7144be11308
  have hBridge52 : q11EdgeS003G029082P07AtanSeries.hi = N3.frac (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b68a3268bbf2a936
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanH0) - ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanP6) / (13 : Rat))) = q11EdgeS003G029082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanH0) + ((q11EdgeS003G029082P07AtanDown * q11EdgeS003G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P07AtanUp - q11EdgeS003G029082P07AtanDown)) = q11EdgeS003G029082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f086e00bc5e5b518 : q11EdgeS003G029082P07AtanShifted.lo = N3.frac (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a672af805a674fd0 : q11EdgeS003G029082P07AtanShifted.hi = N3.frac (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanShifted_exact : atanS q11EdgeS003G029082P07AtanReduced = q11EdgeS003G029082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P07AtanReduced q11EdgeS003G029082P07AtanRatio q11EdgeS003G029082P07AtanIndex q11EdgeS003G029082P07AtanSeries q11EdgeS003G029082P07AtanShifted
    q11EdgeS003G029082P07AtanIndex_exact q11EdgeS003G029082P07AtanRatio_exact q11EdgeS003G029082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P07AtanSeries.lo = N3.frac (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_874bf7144be11308
  have hBridge9 : q11EdgeS003G029082P07AtanSeries.hi = N3.frac (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b68a3268bbf2a936
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (170433126872712703384472404543731218817310334616583755706751566067479877351481752745588836825769705220211645591342523269438049701652308913207685637822803359 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P07AtanSeries.lo) = N3.frac (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (170433126874622213617123891729996132957951424804432025021230690973881910189574076973365174953719278221726563500830756143099445550734928235628754199121695329 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P07AtanSeries.hi) = N3.frac (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P07AtanShifted.lo = N3.frac (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f086e00bc5e5b518
  have hBridge21 : q11EdgeS003G029082P07AtanShifted.hi = N3.frac (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a672af805a674fd0
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P07AtanSeries.lo) = q11EdgeS003G029082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P07AtanSeries.hi) = q11EdgeS003G029082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d9dc7e0ec57005d0 : q11EdgeS003G029082P07AtanPositive.lo = N3.frac (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8087385c32c9b8b8 : q11EdgeS003G029082P07AtanPositive.hi = N3.frac (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P07AtanPositive_exact : atanP q11EdgeS003G029082P07AtanMagnitude = q11EdgeS003G029082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P07AtanMagnitude q11EdgeS003G029082P07AtanReduced q11EdgeS003G029082P07AtanShifted q11EdgeS003G029082P07AtanPositive
    q11EdgeS003G029082P07AtanReduced_exact q11EdgeS003G029082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P07AtanMagnitude = N3.frac (774180507120519322163) (261937197381250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (261937197381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261937197381249999999 rfl
  have hInt7 : (1 : Int) * 261937197381250000000 < (774180507120519322163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512243309739269322162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P07AtanShifted.lo = N3.frac (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f086e00bc5e5b518
  have hBridge24 : q11EdgeS003G029082P07AtanShifted.hi = N3.frac (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a672af805a674fd0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (65247468665224709943340626210188039258760511773898776870506108660711269430266334238215766111083363466478373210891569067266991754933969216714678128661005210463486843132561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P07AtanShifted.hi) = N3.frac (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (65247468665042604856361178167857289480408576398437242794174849502848025288538745985967903062662747849184466597218972388329491379212840801587519158041230963636230757180783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P07AtanShifted.lo) = N3.frac (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P07AtanPositive.lo = N3.frac (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9dc7e0ec57005d0
  have hBridge46 : q11EdgeS003G029082P07AtanPositive.hi = N3.frac (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8087385c32c9b8b8
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P07AtanShifted.hi) = q11EdgeS003G029082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P07AtanShifted.lo) = q11EdgeS003G029082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P07AtanValue_exact : atanI q11EdgeS003G029082P07AtanArgument = q11EdgeS003G029082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P07AtanArgument q11EdgeS003G029082P07AtanMagnitude q11EdgeS003G029082P07AtanPositive q11EdgeS003G029082P07AtanValue
    q11EdgeS003G029082P07AtanMagnitude_exact q11EdgeS003G029082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P07AtanArgument = N3.frac (774180507120519322163) (261937197381250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (261937197381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261937197381249999999 rfl
  have hInt7 : (0 : Int) * 261937197381250000000 ≤ (774180507120519322163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774180507120519322163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P07AtanPositive.lo = N3.frac (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9dc7e0ec57005d0
  have hBridge10 : q11EdgeS003G029082P07AtanPositive.hi = N3.frac (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8087385c32c9b8b8
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1368392185471 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80580286114646958638563699594280103877889000305047877972353706996801120469375290624935157867153656252340367853868615768069930553201939416631756807024772440225656428560384 rfl
  have hInt13 : (248898757713634026628558362340503671582838783119926181868206216733611337370198911701028563691703737112496735648671325550927306414821511678021429889712135850510429711394159 : Int) * 1099511627776 < ((1368392185471 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119411413012796767672666945335189302333589191106640833836287324464638694606374174062452132319505893388042784661493178121104048560715985293230417028239227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P07AtanPositive.lo) = N3.frac (1368392185471) 1099511627776 := root129_rdn_cert (1368392185471 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1368392185473 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80815248697732205654950748390599600920955806112307314688586986174975177012525213576989044275273575665584528846973291389105019214499094117272742347463371359772639003410431 rfl
  have hInt17 : (248898757713816131716537768878471639992746871720035062975594866848533025070969705110583625815503100053227578713277219978066722553119449062594458755901499720886996666522257 : Int) * 1099511627776 ≤ (1368392185473 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119176450429711520656279896538869805290522385299381397120054045286464638063224251110398245911385973974798623668388502500068959899418830592589431487800628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G029082P07AtanPositive.hi) = N3.frac (1368392185473) 1099511627776 := root129_rup_cert (1368392185473 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P07AtanValue.lo = N3.frac (1368392185471) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G029082P07AtanValue.hi = N3.frac (1368392185473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1368392185471 : Int) * 1099511627776 = (1368392185471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P07AtanPositive.lo) = q11EdgeS003G029082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1368392185473 : Int) * 1099511627776 = (1368392185473 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P07AtanPositive.hi) = q11EdgeS003G029082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P07 : EV := ⟨⟨((-226412958399 : Rat) / 549755813888), ((-226412958397 : Rat) / 549755813888)⟩, ⟨((258715107343 : Rat) / 1099511627776), ((258715107345 : Rat) / 1099511627776)⟩, ⟨((1368392185471 : Rat) / 1099511627776), ((1368392185473 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G029082P07AtU_exact : edge q11EdgeS003G029082P07U q11EdgeS003G029082Y = q11EdgeS003G029082P07 := by
  refine q11Edge082_exact q11EdgeS003G029082P07U q11EdgeS003G029082Y q11EdgeS003G029082P07LogArgument q11EdgeS003G029082P07AtanArgument q11EdgeS003G029082P07LogValue q11EdgeS003G029082P07AtanValue q11EdgeS003G029082P07
    q11EdgeS003G029082P07LogArgument_exact q11EdgeS003G029082P07AtanArgument_exact q11EdgeS003G029082P07LogValue_exact q11EdgeS003G029082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P07U = N3.frac (774180507120519322163) (645933573462578950625) := rfl
  have hBridge5 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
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
  have hInt17 : 0 < (645933573462578950625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645933573462578950624 rfl
  have hInt18 : (0 : Int) * 645933573462578950625 ≤ (774180507120519322163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774180507120519322163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P07LogValue.lo = N3.frac (258715107343) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G029082P07LogValue.hi = N3.frac (258715107345) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (258715107343 : Int) * (1099511627776 : Int) = (258715107343 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.lo) = N3.frac (258715107343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (258715107345 : Int) * (1099511627776 : Int) = (258715107345 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.hi) = N3.frac (258715107345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P07AtanValue.lo = N3.frac (1368392185471) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G029082P07AtanValue.hi = N3.frac (1368392185473) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((258715107343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-840796520433 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.lo) - (1 : Rat)) = N3.frac (-840796520433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (774180507120519322163 : Int) * (-840796520433 : Int) * (710211474793008658624607682560000 : Int) = (-650928276573988026250594139256579 : Int) * 645933573462578950625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.lo) - (1 : Rat))) = N3.frac (-650928276573988026250594139256579) (710211474793008658624607682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (1368392185471 : Int) * (8877643434912608232807596032 : Int) = (4480410174758467318722734375 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.lo) = N3.frac (4480410174758467318722734375) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-650928276573988026250594139256579 : Int) * 8877643434912608232807596032 + (4480410174758467318722734375 : Int) * 710211474793008658624607682560000) * (710211474793008658624607682560000 : Int) = (-292495462593310640752775389256579 : Int) * 710211474793008658624607682560000 * 8877643434912608232807596032 := rfl
  have hBridge57 : ((q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.lo)) = N3.frac (-292495462593310640752775389256579) (710211474793008658624607682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((258715107345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-840796520431 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.hi) - (1 : Rat)) = N3.frac (-840796520431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (645933573462578950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (774180507120519322163 : Int) * (-840796520431 : Int) * (710211474793008658624607682560000 : Int) = (-650928276572439665236353100612253 : Int) * 645933573462578950625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.hi) - (1 : Rat))) = N3.frac (-650928276572439665236353100612253) (710211474793008658624607682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (1368392185473 : Int) * (8877643434912608232807596032 : Int) = (4480410174765015748657265625 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.hi) = N3.frac (4480410174765015748657265625) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-650928276572439665236353100612253 : Int) * 8877643434912608232807596032 + (4480410174765015748657265625 : Int) * 710211474793008658624607682560000) * (710211474793008658624607682560000 : Int) = (-292495462591238405343771850612253 : Int) * 710211474793008658624607682560000 * 8877643434912608232807596032 := rfl
  have hBridge77 : ((q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.hi)) = N3.frac (-292495462591238405343771850612253) (710211474793008658624607682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (710211474793008658624607682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-452825916798 : Int) * 710211474793008658624607682560000 ≤ (-292495462593310640752775389256579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538712219534553347092956835741696 rfl
  have hInt80 : (-292495462593310640752775389256579 : Int) * 1099511627776 < ((-452825916798 : Int)+1) * 710211474793008658624607682560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171499255258455311531650846818303 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.lo))) = N3.frac (-452825916798) 1099511627776 := root129_rdn_cert (-452825916798 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (710211474793008658624607682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-452825916794 : Int)-1) * 710211474793008658624607682560000 < (-292495462591238405343771850612253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686524722844073272186134354460671 rfl
  have hInt84 : (-292495462591238405343771850612253 : Int) * 1099511627776 ≤ (-452825916794 : Int) * 710211474793008658624607682560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23686751948935386438473328099328 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.hi))) = N3.frac (-452825916794) 1099511627776 := root129_rup_cert (-452825916794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P07.g.lo = N3.frac (-226412958399) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-452825916798 : Int) * 549755813888 = (-226412958399 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.lo))) = q11EdgeS003G029082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P07.g.hi = N3.frac (-226412958397) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-452825916794 : Int) * 549755813888 = (-226412958397 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P07AtanValue.hi))) = q11EdgeS003G029082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P07.l.lo = N3.frac (258715107343) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (258715107343 : Int) * 1099511627776 = (258715107343 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.lo) = q11EdgeS003G029082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P07.l.hi = N3.frac (258715107345) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (258715107345 : Int) * 1099511627776 = (258715107345 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P07LogValue.hi) = q11EdgeS003G029082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P07.a.lo = N3.frac (1368392185471) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1368392185471 : Int) * 1099511627776 = (1368392185471 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G029082P07AtanValue.lo = q11EdgeS003G029082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P07.a.hi = N3.frac (1368392185473) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1368392185473 : Int) * 1099511627776 = (1368392185473 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G029082P07AtanValue.hi = q11EdgeS003G029082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P07_exact : edge (q11EdgeS003G029082X - pinnedEdge 7) q11EdgeS003G029082Y = q11EdgeS003G029082P07 := by
  rw [q11EdgeS003G029082P07U_exact]
  exact q11EdgeS003G029082P07AtU_exact

end Li2Lean.P0.Q11Data
end
