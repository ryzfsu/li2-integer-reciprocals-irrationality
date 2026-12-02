/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082P07U : Rat := ((29982277739141365307 : Rat) / 26609725737812605625)
def q11EdgeS004G000082P07LogArgument : Rat := ((1109976046968588988866848485896023204249 : Rat) / 708077503841606618796847269151781640625)
def q11EdgeS004G000082P07AtanArgument : Rat := ((29982277739141365307 : Rat) / 14527183778750000000)
theorem q11EdgeS004G000082P07U_exact : q11EdgeS004G000082X - pinnedEdge 7 = q11EdgeS004G000082P07U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (36 : Int) * 212877805902500845000) * (26609725737812605625 : Int) = (29982277739141365307 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 7) = N3.frac (29982277739141365307) (26609725737812605625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P07U = N3.frac (29982277739141365307) (26609725737812605625) := rfl
  have hInt9 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29982277739141365307 : Int) * 26609725737812605625 = (29982277739141365307 : Int) * 26609725737812605625 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 7) = q11EdgeS004G000082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P07LogArgument_exact : q11EdgeS004G000082P07U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P07LogArgument := by
  have hBridge1 : q11EdgeS004G000082P07U = N3.frac (29982277739141365307) (26609725737812605625) := rfl
  have hInt2 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29982277739141365307 : Int) * (29982277739141365307 : Int) * (708077503841606618796847269151781640625 : Int) = (898936978427011859915285985896023204249 : Int) * 26609725737812605625 * 26609725737812605625 := rfl
  have hBridge6 : (q11EdgeS004G000082P07U * q11EdgeS004G000082P07U) = N3.frac (898936978427011859915285985896023204249) (708077503841606618796847269151781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07U ^ 2) = (q11EdgeS004G000082P07U * q11EdgeS004G000082P07U) := pow_two q11EdgeS004G000082P07U
  have hBridge8 : (q11EdgeS004G000082P07U ^ 2) = N3.frac (898936978427011859915285985896023204249) (708077503841606618796847269151781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((898936978427011859915285985896023204249 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 708077503841606618796847269151781640625) * (708077503841606618796847269151781640625 : Int) = (1109976046968588988866848485896023204249 : Int) * 708077503841606618796847269151781640625 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P07U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (1109976046968588988866848485896023204249) (708077503841606618796847269151781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P07LogArgument = N3.frac (1109976046968588988866848485896023204249) (708077503841606618796847269151781640625) := rfl
  have hInt23 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1109976046968588988866848485896023204249 : Int) * 708077503841606618796847269151781640625 = (1109976046968588988866848485896023204249 : Int) * 708077503841606618796847269151781640625 := rfl
  have hBridge26 : ((q11EdgeS004G000082P07U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P07AtanArgument_exact : q11EdgeS004G000082P07U / q11EdgeS004G000082Y = q11EdgeS004G000082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P07U = N3.frac (29982277739141365307) (26609725737812605625) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14527183778750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29982277739141365307 : Int) * 42575561180500169 * (14527183778750000000 : Int) = (29982277739141365307 : Int) * 26609725737812605625 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P07U / q11EdgeS004G000082Y) = N3.frac (29982277739141365307) (14527183778750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P07AtanArgument = N3.frac (29982277739141365307) (14527183778750000000) := rfl
  have hInt10 : (14527183778750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14527183778750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29982277739141365307 : Int) * 14527183778750000000 = (29982277739141365307 : Int) * 14527183778750000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P07U / q11EdgeS004G000082Y) = q11EdgeS004G000082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P07LogK : Int := 1
def q11EdgeS004G000082P07LogDown : Rat := ((430896181411 : Rat) / 549755813888)
def q11EdgeS004G000082P07LogUp : Rat := ((861792362823 : Rat) / 1099511627776)
def q11EdgeS004G000082P07LogY : Rat := ((-118859632477 : Rat) / 980651995299)
theorem q11EdgeS004G000082P07LogK_exact : logRed q11EdgeS004G000082P07LogArgument = q11EdgeS004G000082P07LogK := by
  have hBridge1 : q11EdgeS004G000082P07LogArgument = N3.frac (1109976046968588988866848485896023204249) (708077503841606618796847269151781640625) := rfl
  have hInt2 : (708077503841606618796847269151781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-216451947972802080344752418468017048001 : Int) * 1109976046968588988866848485896023204249 + (339308163677017070466786322350079141754 : Int) * 708077503841606618796847269151781640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P07LogArgument.num = (1109976046968588988866848485896023204249 : Int) ∧ q11EdgeS004G000082P07LogArgument.den = (708077503841606618796847269151781640625 : Nat) := N3.canonical hInt2 (-216451947972802080344752418468017048001) (339308163677017070466786322350079141754) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1109976046968588988866848485896023204249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1109976046968588988866848485896023204249 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1109976046968588988866848485896023204249 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 708077503841606618796847269151781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (708077503841606618796847269151781640625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 708077503841606618796847269151781640625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1109976046968588988866848485896023204249 : Int) * 1 * (708077503841606618796847269151781640625 : Int) = (1109976046968588988866848485896023204249 : Int) * 708077503841606618796847269151781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P07LogArgument / pow2z (0 : Int)) = N3.frac (1109976046968588988866848485896023204249) (708077503841606618796847269151781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (708077503841606618796847269151781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708077503841606618796847269151781640624 rfl
  have hInt41 : (4 : Int) * 708077503841606618796847269151781640625 < (1109976046968588988866848485896023204249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497618125539340491413156381080943050246 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 129 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1109976046968588988866848485896023204249 : Int) - (Nat.log2 708077503841606618796847269151781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G000082P07LogDown_exact : rdn (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK) = q11EdgeS004G000082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogArgument = N3.frac (1109976046968588988866848485896023204249) (708077503841606618796847269151781640625) := rfl
  have hInt10 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416155007683213237593694538303563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109976046968588988866848485896023204249 : Int) * 1 * (1416155007683213237593694538303563281250 : Int) = (1109976046968588988866848485896023204249 : Int) * 708077503841606618796847269151781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK) = N3.frac (1109976046968588988866848485896023204249) (1416155007683213237593694538303563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1416155007683213237593694538303563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (861792362822 : Int) * 1416155007683213237593694538303563281250 ≤ (1109976046968588988866848485896023204249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279209399760026677553267538448479932724 rfl
  have hInt18 : (1109976046968588988866848485896023204249 : Int) * 1099511627776 < ((861792362822 : Int)+1) * 1416155007683213237593694538303563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136945607923186560040426999855083348525 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK)) = N3.frac (861792362822) 1099511627776 := root129_rdn_cert (861792362822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P07LogDown = N3.frac (430896181411) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861792362822 : Int) * 549755813888 = (430896181411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK)) = q11EdgeS004G000082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P07LogUp_exact : rup (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK) = q11EdgeS004G000082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogArgument = N3.frac (1109976046968588988866848485896023204249) (708077503841606618796847269151781640625) := rfl
  have hInt10 : (708077503841606618796847269151781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416155007683213237593694538303563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109976046968588988866848485896023204249 : Int) * 1 * (1416155007683213237593694538303563281250 : Int) = (1109976046968588988866848485896023204249 : Int) * 708077503841606618796847269151781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK) = N3.frac (1109976046968588988866848485896023204249) (1416155007683213237593694538303563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1416155007683213237593694538303563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((861792362823 : Int)-1) * 1416155007683213237593694538303563281250 < (1109976046968588988866848485896023204249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279209399760026677553267538448479932723 rfl
  have hInt18 : (1109976046968588988866848485896023204249 : Int) * 1099511627776 ≤ (861792362823 : Int) * 1416155007683213237593694538303563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136945607923186560040426999855083348526 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK)) = N3.frac (861792362823) 1099511627776 := root129_rup_cert (861792362823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P07LogUp = N3.frac (861792362823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861792362823 : Int) * 1099511627776 = (861792362823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P07LogArgument / pow2z q11EdgeS004G000082P07LogK)) = q11EdgeS004G000082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P07LogY_exact : logCoordinate q11EdgeS004G000082P07LogDown = q11EdgeS004G000082P07LogY := by
  have hBridge1 : q11EdgeS004G000082P07LogDown = N3.frac (430896181411) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((430896181411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-118859632477 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P07LogDown - (1 : Rat)) = N3.frac (-118859632477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((430896181411 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (980651995299 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P07LogDown + (1 : Rat)) = N3.frac (980651995299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-118859632477 : Int) * 549755813888 * (980651995299 : Int) = (-118859632477 : Int) * 549755813888 * (980651995299 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P07LogDown - (1 : Rat)) / (q11EdgeS004G000082P07LogDown + (1 : Rat))) = N3.frac (-118859632477) (980651995299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P07LogDown = ((q11EdgeS004G000082P07LogDown - (1 : Rat)) / (q11EdgeS004G000082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P07LogDown = N3.frac (-118859632477) (980651995299) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt23 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-118859632477 : Int) * 980651995299 = (-118859632477 : Int) * 980651995299 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P07LogDown = q11EdgeS004G000082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P07LogH0 : Rat := ((318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172 : Rat) / 316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385)
def q11EdgeS004G000082P07LogH1 : Rat := ((110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803 : Rat) / 329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385)
def q11EdgeS004G000082P07LogH2 : Rat := ((69209513233806196079693940529545974517272214111389817955800813237871283552 : Rat) / 342412986375477957583450053426886615446847179722160804172259274916060607385)
def q11EdgeS004G000082P07LogH3 : Rat := ((10290712212993644263844707641317040170401906684135 : Rat) / 71211542071550362207643870234525303331664975027677)
def q11EdgeS004G000082P07LogH4 : Rat := ((1189512244979568524165908 : Rat) / 10578461694723009099093411)
def q11EdgeS004G000082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P07LogP1 : Rat := ((14127612232567513155529 : Rat) / 961678335883909918099401)
def q11EdgeS004G000082P07LogP2 : Rat := ((199589427393791233420066908843154482943269841 : Rat) / 924825221708446262436933379669159783528116558801)
def q11EdgeS004G000082P07LogP3 : Rat := ((2819722035939670535870181153011857416922865763333852586959248100889 : Rat) / 889384380196046643073896242667237962199603064213404686161712402379378201)
def q11EdgeS004G000082P07LogP4 : Rat := ((39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281 : Rat) / 855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601)
def q11EdgeS004G000082P07LogP5 : Rat := ((562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649 : Rat) / 822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001)
def q11EdgeS004G000082P07LogP6 : Rat := ((7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321 : Rat) / 791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401)
theorem q11EdgeS004G000082P07LogH6_exact : hsum (q11EdgeS004G000082P07LogY ^ 2) 6 0 = q11EdgeS004G000082P07LogH6 := by
  have hBridge1 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt2 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge6 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge8 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P07LogH5_exact : hsum (q11EdgeS004G000082P07LogY ^ 2) 5 1 = q11EdgeS004G000082P07LogH5 := by
  have hBridge1 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt2 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge6 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge8 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14127612232567513155529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 961678335883909918099401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH6)) = q11EdgeS004G000082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 5 0 q11EdgeS004G000082P07LogH6 q11EdgeS004G000082P07LogH5 q11EdgeS004G000082P07LogH6_exact hBridge32
theorem q11EdgeS004G000082P07LogH4_exact : hsum (q11EdgeS004G000082P07LogY ^ 2) 4 2 = q11EdgeS004G000082P07LogH4 := by
  have hBridge1 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt2 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge6 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge8 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogH4 = N3.frac (1189512244979568524165908) (10578461694723009099093411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10578461694723009099093411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14127612232567513155529 : Int) * (1 : Int) * (10578461694723009099093411 : Int) = (14127612232567513155529 : Int) * 961678335883909918099401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH5) = N3.frac (14127612232567513155529) (10578461694723009099093411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10578461694723009099093411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10578461694723009099093411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10578461694723009099093411 + (14127612232567513155529 : Int) * 9) * (10578461694723009099093411 : Int) = (1189512244979568524165908 : Int) * 9 * 10578461694723009099093411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH5)) = N3.frac (1189512244979568524165908) (10578461694723009099093411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10578461694723009099093411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10578461694723009099093411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1189512244979568524165908 : Int) * 10578461694723009099093411 = (1189512244979568524165908 : Int) * 10578461694723009099093411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH5)) = q11EdgeS004G000082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 4 1 q11EdgeS004G000082P07LogH5 q11EdgeS004G000082P07LogH4 q11EdgeS004G000082P07LogH5_exact hBridge32
theorem q11EdgeS004G000082P07LogH3_exact : hsum (q11EdgeS004G000082P07LogY ^ 2) 3 3 = q11EdgeS004G000082P07LogH3 := by
  have hBridge1 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt2 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge6 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge8 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogH3 = N3.frac (10290712212993644263844707641317040170401906684135) (71211542071550362207643870234525303331664975027677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P07LogH4 = N3.frac (1189512244979568524165908) (10578461694723009099093411) := rfl
  have hInt19 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10578461694723009099093411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10173077438792908886806267176360757618809282146811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14127612232567513155529 : Int) * (1189512244979568524165908 : Int) * (10173077438792908886806267176360757618809282146811 : Int) = (16804967742962196719777209279468935941803505332 : Int) * 961678335883909918099401 * 10578461694723009099093411 := rfl
  have hBridge23 : ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH4) = N3.frac (16804967742962196719777209279468935941803505332) (10173077438792908886806267176360757618809282146811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10173077438792908886806267176360757618809282146811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71211542071550362207643870234525303331664975027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10173077438792908886806267176360757618809282146811 + (16804967742962196719777209279468935941803505332 : Int) * 7) * (71211542071550362207643870234525303331664975027677 : Int) = (10290712212993644263844707641317040170401906684135 : Int) * 7 * 10173077438792908886806267176360757618809282146811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH4)) = N3.frac (10290712212993644263844707641317040170401906684135) (71211542071550362207643870234525303331664975027677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71211542071550362207643870234525303331664975027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71211542071550362207643870234525303331664975027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10290712212993644263844707641317040170401906684135 : Int) * 71211542071550362207643870234525303331664975027677 = (10290712212993644263844707641317040170401906684135 : Int) * 71211542071550362207643870234525303331664975027677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH4)) = q11EdgeS004G000082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 3 2 q11EdgeS004G000082P07LogH4 q11EdgeS004G000082P07LogH3 q11EdgeS004G000082P07LogH4_exact hBridge32
theorem q11EdgeS004G000082P07LogH2_exact : hsum (q11EdgeS004G000082P07LogY ^ 2) 2 4 = q11EdgeS004G000082P07LogH2 := by
  have hBridge1 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt2 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge6 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge8 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogH2 = N3.frac (69209513233806196079693940529545974517272214111389817955800813237871283552) (342412986375477957583450053426886615446847179722160804172259274916060607385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P07LogH3 = N3.frac (10290712212993644263844707641317040170401906684135) (71211542071550362207643870234525303331664975027677) := rfl
  have hInt19 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71211542071550362207643870234525303331664975027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68482597275095591516690010685377323089369435944432160834451854983212121477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14127612232567513155529 : Int) * (10290712212993644263844707641317040170401906684135 : Int) * (68482597275095591516690010685377323089369435944432160834451854983212121477 : Int) = (145383191742120912600785968833730285580555633391531424269791650931832415 : Int) * 961678335883909918099401 * 71211542071550362207643870234525303331664975027677 := rfl
  have hBridge23 : ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH3) = N3.frac (145383191742120912600785968833730285580555633391531424269791650931832415) (68482597275095591516690010685377323089369435944432160834451854983212121477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68482597275095591516690010685377323089369435944432160834451854983212121477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342412986375477957583450053426886615446847179722160804172259274916060607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68482597275095591516690010685377323089369435944432160834451854983212121477 + (145383191742120912600785968833730285580555633391531424269791650931832415 : Int) * 5) * (342412986375477957583450053426886615446847179722160804172259274916060607385 : Int) = (69209513233806196079693940529545974517272214111389817955800813237871283552 : Int) * 5 * 68482597275095591516690010685377323089369435944432160834451854983212121477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH3)) = N3.frac (69209513233806196079693940529545974517272214111389817955800813237871283552) (342412986375477957583450053426886615446847179722160804172259274916060607385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342412986375477957583450053426886615446847179722160804172259274916060607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342412986375477957583450053426886615446847179722160804172259274916060607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69209513233806196079693940529545974517272214111389817955800813237871283552 : Int) * 342412986375477957583450053426886615446847179722160804172259274916060607385 = (69209513233806196079693940529545974517272214111389817955800813237871283552 : Int) * 342412986375477957583450053426886615446847179722160804172259274916060607385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH3)) = q11EdgeS004G000082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 2 3 q11EdgeS004G000082P07LogH3 q11EdgeS004G000082P07LogH2 q11EdgeS004G000082P07LogH3_exact hBridge32
theorem q11EdgeS004G000082P07LogH1_exact : hsum (q11EdgeS004G000082P07LogY ^ 2) 1 5 = q11EdgeS004G000082P07LogH1 := by
  have hBridge1 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt2 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge6 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge8 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogH1 = N3.frac (110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803) (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P07LogH2 = N3.frac (69209513233806196079693940529545974517272214111389817955800813237871283552) (342412986375477957583450053426886615446847179722160804172259274916060607385) := rfl
  have hInt19 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342412986375477957583450053426886615446847179722160804172259274916060607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14127612232567513155529 : Int) * (69209513233806196079693940529545974517272214111389817955800813237871283552 : Int) * (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) = (977765165771963600900818000537913484347038328609770379416452162742795254921584335879329035559008 : Int) * 961678335883909918099401 * 342412986375477957583450053426886615446847179722160804172259274916060607385 := rfl
  have hBridge23 : ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH2) = N3.frac (977765165771963600900818000537913484347038328609770379416452162742795254921584335879329035559008) (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 + (977765165771963600900818000537913484347038328609770379416452162742795254921584335879329035559008 : Int) * 3) * (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) = (110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803 : Int) * 3 * 329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH2)) = N3.frac (110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803) (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803 : Int) * 329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 = (110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803 : Int) * 329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH2)) = q11EdgeS004G000082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 1 4 q11EdgeS004G000082P07LogH2 q11EdgeS004G000082P07LogH1 q11EdgeS004G000082P07LogH2_exact hBridge32
theorem q11EdgeS004G000082P07LogH0_exact : hsum (q11EdgeS004G000082P07LogY ^ 2) 0 6 = q11EdgeS004G000082P07LogH0 := by
  have hBridge1 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt2 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge6 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge8 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P07LogH0 = N3.frac (318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172) (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P07LogH1 = N3.frac (110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803) (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385) := rfl
  have hInt19 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14127612232567513155529 : Int) * (110741482139975150874691785631315601457719292598696285448555728296030358365060529841758290657117803 : Int) * (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) = (1564512717733369725650556863461440333135435647322687537574167297435067794442461605732961654106493710092284379344813782787 : Int) * 961678335883909918099401 * 329291150922609561821372902892333063920116762810259545207417828399862689330416836517636884864676385 := rfl
  have hBridge23 : ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH1) = N3.frac (1564512717733369725650556863461440333135435647322687537574167297435067794442461605732961654106493710092284379344813782787) (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 + (1564512717733369725650556863461440333135435647322687537574167297435067794442461605732961654106493710092284379344813782787 : Int) * 1) * (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) = (318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172 : Int) * 1 * 316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH1)) = N3.frac (318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172) (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172 : Int) * 316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 = (318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172 : Int) * 316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P07LogY ^ 2) * q11EdgeS004G000082P07LogH1)) = q11EdgeS004G000082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 0 5 q11EdgeS004G000082P07LogH1 q11EdgeS004G000082P07LogH0 q11EdgeS004G000082P07LogH1_exact hBridge32
theorem q11EdgeS004G000082P07LogP0_exact : (q11EdgeS004G000082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P07LogP0 := by
  have hBridge1 : q11EdgeS004G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P07LogP1_exact : (q11EdgeS004G000082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P07LogP1 := by
  have hBridge1 : q11EdgeS004G000082P07LogP1 = N3.frac (14127612232567513155529) (961678335883909918099401) := rfl
  have hBridge2 : q11EdgeS004G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt4 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge8 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge10 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14127612232567513155529 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 1 * 961678335883909918099401 := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogP0 * (q11EdgeS004G000082P07LogY ^ 2)) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14127612232567513155529 : Int) * 961678335883909918099401 = (14127612232567513155529 : Int) * 961678335883909918099401 := rfl
  have hBridge19 : (q11EdgeS004G000082P07LogP0 * (q11EdgeS004G000082P07LogY ^ 2)) = q11EdgeS004G000082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 0 q11EdgeS004G000082P07LogP0 q11EdgeS004G000082P07LogP1 q11EdgeS004G000082P07LogP0_exact hBridge19
theorem q11EdgeS004G000082P07LogP2_exact : (q11EdgeS004G000082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P07LogP2 := by
  have hBridge1 : q11EdgeS004G000082P07LogP2 = N3.frac (199589427393791233420066908843154482943269841) (924825221708446262436933379669159783528116558801) := rfl
  have hBridge2 : q11EdgeS004G000082P07LogP1 = N3.frac (14127612232567513155529) (961678335883909918099401) := rfl
  have hBridge3 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt4 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge8 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge10 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge9.trans hBridge8
  have hInt11 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (924825221708446262436933379669159783528116558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14127612232567513155529 : Int) * (14127612232567513155529 : Int) * (924825221708446262436933379669159783528116558801 : Int) = (199589427393791233420066908843154482943269841 : Int) * 961678335883909918099401 * 961678335883909918099401 := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogP1 * (q11EdgeS004G000082P07LogY ^ 2)) = N3.frac (199589427393791233420066908843154482943269841) (924825221708446262436933379669159783528116558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (924825221708446262436933379669159783528116558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924825221708446262436933379669159783528116558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199589427393791233420066908843154482943269841 : Int) * 924825221708446262436933379669159783528116558801 = (199589427393791233420066908843154482943269841 : Int) * 924825221708446262436933379669159783528116558801 := rfl
  have hBridge19 : (q11EdgeS004G000082P07LogP1 * (q11EdgeS004G000082P07LogY ^ 2)) = q11EdgeS004G000082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 1 q11EdgeS004G000082P07LogP1 q11EdgeS004G000082P07LogP2 q11EdgeS004G000082P07LogP1_exact hBridge19
theorem q11EdgeS004G000082P07LogP3_exact : (q11EdgeS004G000082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P07LogP3 := by
  have hBridge1 : q11EdgeS004G000082P07LogP3 = N3.frac (2819722035939670535870181153011857416922865763333852586959248100889) (889384380196046643073896242667237962199603064213404686161712402379378201) := rfl
  have hBridge2 : q11EdgeS004G000082P07LogP2 = N3.frac (199589427393791233420066908843154482943269841) (924825221708446262436933379669159783528116558801) := rfl
  have hBridge3 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt4 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge8 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge10 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge9.trans hBridge8
  have hInt11 : (924825221708446262436933379669159783528116558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (889384380196046643073896242667237962199603064213404686161712402379378201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199589427393791233420066908843154482943269841 : Int) * (14127612232567513155529 : Int) * (889384380196046643073896242667237962199603064213404686161712402379378201 : Int) = (2819722035939670535870181153011857416922865763333852586959248100889 : Int) * 924825221708446262436933379669159783528116558801 * 961678335883909918099401 := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogP2 * (q11EdgeS004G000082P07LogY ^ 2)) = N3.frac (2819722035939670535870181153011857416922865763333852586959248100889) (889384380196046643073896242667237962199603064213404686161712402379378201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889384380196046643073896242667237962199603064213404686161712402379378201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (889384380196046643073896242667237962199603064213404686161712402379378201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2819722035939670535870181153011857416922865763333852586959248100889 : Int) * 889384380196046643073896242667237962199603064213404686161712402379378201 = (2819722035939670535870181153011857416922865763333852586959248100889 : Int) * 889384380196046643073896242667237962199603064213404686161712402379378201 := rfl
  have hBridge19 : (q11EdgeS004G000082P07LogP2 * (q11EdgeS004G000082P07LogY ^ 2)) = q11EdgeS004G000082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 2 q11EdgeS004G000082P07LogP2 q11EdgeS004G000082P07LogP3 q11EdgeS004G000082P07LogP2_exact hBridge19
theorem q11EdgeS004G000082P07LogP4_exact : (q11EdgeS004G000082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P07LogP4 := by
  have hBridge1 : q11EdgeS004G000082P07LogP4 = N3.frac (39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281) (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601) := rfl
  have hBridge2 : q11EdgeS004G000082P07LogP3 = N3.frac (2819722035939670535870181153011857416922865763333852586959248100889) (889384380196046643073896242667237962199603064213404686161712402379378201) := rfl
  have hBridge3 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt4 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge8 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge10 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge9.trans hBridge8
  have hInt11 : (889384380196046643073896242667237962199603064213404686161712402379378201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2819722035939670535870181153011857416922865763333852586959248100889 : Int) * (14127612232567513155529 : Int) * (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 : Int) = (39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281 : Int) * 889384380196046643073896242667237962199603064213404686161712402379378201 * 961678335883909918099401 := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogP3 * (q11EdgeS004G000082P07LogY ^ 2)) = N3.frac (39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281) (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281 : Int) * 855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 = (39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281 : Int) * 855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 := rfl
  have hBridge19 : (q11EdgeS004G000082P07LogP3 * (q11EdgeS004G000082P07LogY ^ 2)) = q11EdgeS004G000082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 3 q11EdgeS004G000082P07LogP3 q11EdgeS004G000082P07LogP4 q11EdgeS004G000082P07LogP3_exact hBridge19
theorem q11EdgeS004G000082P07LogP5_exact : (q11EdgeS004G000082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P07LogP5 := by
  have hBridge1 : q11EdgeS004G000082P07LogP5 = N3.frac (562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649) (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001) := rfl
  have hBridge2 : q11EdgeS004G000082P07LogP4 = N3.frac (39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281) (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601) := rfl
  have hBridge3 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt4 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge8 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge10 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge9.trans hBridge8
  have hInt11 : (855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39835939527381462426940344793830493374402024943600671421753591144375969238912716940165281 : Int) * (14127612232567513155529 : Int) * (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 : Int) = (562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649 : Int) * 855301690708076783951617929590475490701601981325349468071215138700942050208874900045810090557601 * 961678335883909918099401 := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogP4 * (q11EdgeS004G000082P07LogY ^ 2)) = N3.frac (562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649) (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649 : Int) * 822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 = (562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649 : Int) * 822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 := rfl
  have hBridge19 : (q11EdgeS004G000082P07LogP4 * (q11EdgeS004G000082P07LogY ^ 2)) = q11EdgeS004G000082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 4 q11EdgeS004G000082P07LogP4 q11EdgeS004G000082P07LogP5 q11EdgeS004G000082P07LogP4_exact hBridge19
theorem q11EdgeS004G000082P07LogP6_exact : (q11EdgeS004G000082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P07LogP6 := by
  have hBridge1 : q11EdgeS004G000082P07LogP6 = N3.frac (7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321) (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401) := rfl
  have hBridge2 : q11EdgeS004G000082P07LogP5 = N3.frac (562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649) (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001) := rfl
  have hBridge3 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hInt4 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge8 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge10 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge9.trans hBridge8
  have hInt11 : (822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562786706562854067257537496084028862025383013504831776110569050435055292351551546748565828445037164103118988649 : Int) * (14127612232567513155529 : Int) * (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 : Int) = (7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321 : Int) * 822525106598837900026802006483167562269446313619948793781018954202608467661612386224236908118195518602130242998234097001 * 961678335883909918099401 := rfl
  have hBridge15 : (q11EdgeS004G000082P07LogP5 * (q11EdgeS004G000082P07LogY ^ 2)) = N3.frac (7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321) (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321 : Int) * 791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 = (7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321 : Int) * 791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 := rfl
  have hBridge19 : (q11EdgeS004G000082P07LogP5 * (q11EdgeS004G000082P07LogY ^ 2)) = q11EdgeS004G000082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07LogY ^ 2) 5 q11EdgeS004G000082P07LogP5 q11EdgeS004G000082P07LogP6 q11EdgeS004G000082P07LogP5_exact hBridge19
def q11EdgeS004G000082P07LogPositive : QI := ⟨((247137315633 : Rat) / 549755813888), ((494274631273 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P07LogPositive_exact : logPos q11EdgeS004G000082P07LogArgument q11EdgeS004G000082P07LogK = q11EdgeS004G000082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P07LogArgument q11EdgeS004G000082P07LogK q11EdgeS004G000082P07LogDown q11EdgeS004G000082P07LogUp q11EdgeS004G000082P07LogY q11EdgeS004G000082P07LogH0 q11EdgeS004G000082P07LogP6 q11EdgeS004G000082P07LogPositive
    q11EdgeS004G000082P07LogDown_exact q11EdgeS004G000082P07LogUp_exact q11EdgeS004G000082P07LogY_exact q11EdgeS004G000082P07LogH0_exact q11EdgeS004G000082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P07LogDown = N3.frac (430896181411) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082P07LogUp = N3.frac (861792362823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082P07LogY = N3.frac (-118859632477) (980651995299) := rfl
  have hBridge7 : q11EdgeS004G000082P07LogH0 = N3.frac (318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172) (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385) := rfl
  have hBridge8 : q11EdgeS004G000082P07LogP6 = N3.frac (7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321) (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (430896181411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430896181410 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (980651995299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980651995298 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-118859632477 : Int) * 1 < (0 : Int) * 980651995299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118859632476 rfl
  have hBridge16 : q11EdgeS004G000082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082P07LogY) = N3.frac (118859632477) (980651995299) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-118859632477) (980651995299))
  have hInt18 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-118859632477 : Int) * (318236678758285961235969329359480951806872266391002973143266464665439327844163230302064171279611768371912427933664941128172 : Int) * (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 : Int) = (-37825494677910982070975983160512071747246986666118652567222953457413225271299154283300457092764233591929563833824163438154365670842044 : Int) * 980651995299 * 316672166040552591510318772496019511473736830743680285605692297368004260049720768696331209625505274661820143554320127345385 := rfl
  have hBridge22 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0) = N3.frac (-37825494677910982070975983160512071747246986666118652567222953457413225271299154283300457092764233591929563833824163438154365670842044) (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37825494677910982070975983160512071747246986666118652567222953457413225271299154283300457092764233591929563833824163438154365670842044 : Int) * (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 : Int) = (-75650989355821964141951966321024143494493973332237305134445906914826450542598308566600914185528467183859127667648326876308731341684088 : Int) * 1 * 310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) = N3.frac (-75650989355821964141951966321024143494493973332237305134445906914826450542598308566600914185528467183859127667648326876308731341684088) (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (775700215486839745158918384980602646062904037729533632392611572822598801122563052011055984328966286411613540223610539407904063120354366917865643258274918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118859632477 : Int) * (7950832359963760657149796109161035354503526056103418663370923004555730750042359055265579063491699932533838241728920016967153122590321 : Int) * (775700215486839745158918384980602646062904037729533632392611572822598801122563052011055984328966286411613540223610539407904063120354366917865643258274918899 : Int) = (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117 : Int) * 980651995299 * 791004575736706044241151294198405632262626206846199702622945116976321667654021214103076026793935757404161247599120344802609696444225423393996401 := rfl
  have hBridge32 : ((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) = N3.frac (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117) (775700215486839745158918384980602646062904037729533632392611572822598801122563052011055984328966286411613540223610539407904063120354366917865643258274918899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (980651995299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-118859632477 : Int) * (-118859632477 : Int) * (961678335883909918099401 : Int) = (14127612232567513155529 : Int) * 980651995299 * 980651995299 := rfl
  have hBridge37 : (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) = N3.frac (14127612232567513155529) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082P07LogY ^ 2) = (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogY) := pow_two q11EdgeS004G000082P07LogY
  have hBridge39 : (q11EdgeS004G000082P07LogY ^ 2) = N3.frac (14127612232567513155529) (961678335883909918099401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 961678335883909918099401 - (14127612232567513155529 : Int) * 1) * (961678335883909918099401 : Int) = (947550723651342404943872 : Int) * 1 * 961678335883909918099401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2)) = N3.frac (947550723651342404943872) (961678335883909918099401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (775700215486839745158918384980602646062904037729533632392611572822598801122563052011055984328966286411613540223610539407904063120354366917865643258274918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (961678335883909918099401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (764304729653164860358877726782066628101613557841380884646829534211758293626232621924353332611139089129945746077340755965145395826044772391653448148454473728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (947550723651342404943872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117 : Int) * 961678335883909918099401 * (764304729653164860358877726782066628101613557841380884646829534211758293626232621924353332611139089129945746077340755965145395826044772391653448148454473728 : Int) = (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117 : Int) * 775700215486839745158918384980602646062904037729533632392611572822598801122563052011055984328966286411613540223610539407904063120354366917865643258274918899 * (947550723651342404943872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))) = N3.frac (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117) (764304729653164860358877726782066628101613557841380884646829534211758293626232621924353332611139089129945746077340755965145395826044772391653448148454473728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (764304729653164860358877726782066628101613557841380884646829534211758293626232621924353332611139089129945746077340755965145395826044772391653448148454473728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117 : Int) * (382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 : Int) = (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117 : Int) * 1 * 764304729653164860358877726782066628101613557841380884646829534211758293626232621924353332611139089129945746077340755965145395826044772391653448148454473728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2)))) = N3.frac (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117) (382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G000082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G000082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((861792362823 : Int) * 549755813888 - (430896181411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G000082P07LogUp - q11EdgeS004G000082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (861792362822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (430896181411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (861792362822 : Int) = (1 : Int) * 1099511627776 * (430896181411 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082P07LogUp - q11EdgeS004G000082P07LogDown) / q11EdgeS004G000082P07LogDown) = N3.frac (1) (861792362822) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (147128660458234235619083962405547825909560609884465820294514685335763471523049779720438016527644274657514556119888095523290488696513618685393288768577486192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75650989355821964141951966321024143494493973332237305134445906914826450542598308566600914185528467183859127667648326876308731341684088 : Int) * 382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 - (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117 : Int) * 310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115) * (147128660458234235619083962405547825909560609884465820294514685335763471523049779720438016527644274657514556119888095523290488696513618685393288768577486192640 : Int) = (-35841574854888389572389239729006461057289539951095632322765274527302905499189047205928441966356731506120376707254818733649119296605764566204625442617317974413 : Int) * 310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 * 382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) = N3.frac (-35841574854888389572389239729006461057289539951095632322765274527302905499189047205928441966356731506120376707254818733649119296605764566204625442617317974413) (147128660458234235619083962405547825909560609884465820294514685335763471523049779720438016527644274657514556119888095523290488696513618685393288768577486192640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (147128660458234235619083962405547825909560609884465820294514685335763471523049779720438016527644274657514556119888095523290488696513618685393288768577486192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14031282468627379953297039261393339720684109676786977796031445058418604996018388721507836964382579293967681514729318191842125768329011791743592144830464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35841574854888389572389239729006461057289539951095632322765274527302905499189047205928441966356731506120376707254818733649119296605764566204625442617317974413 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 147128660458234235619083962405547825909560609884465820294514685335763471523049779720438016527644274657514556119888095523290488696513618685393288768577486192640) * (14031282468627379953297039261393339720684109676786977796031445058418604996018388721507836964382579293967681514729318191842125768329011791743592144830464000000000000000000000 : Int) = (6307624942903345292170435434800670881875057682583097646812132973512806080075042934876874418986096042558940599766528742277379785481288078338003071040605263649053971126351363 : Int) * 147128660458234235619083962405547825909560609884465820294514685335763471523049779720438016527644274657514556119888095523290488696513618685393288768577486192640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) + ((q11EdgeS004G000082P07LogK : Rat) * L2.lo)) = N3.frac (6307624942903345292170435434800670881875057682583097646812132973512806080075042934876874418986096042558940599766528742277379785481288078338003071040605263649053971126351363) (14031282468627379953297039261393339720684109676786977796031445058418604996018388721507836964382579293967681514729318191842125768329011791743592144830464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75650989355821964141951966321024143494493973332237305134445906914826450542598308566600914185528467183859127667648326876308731341684088 : Int) * 382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 + (945033012191531160747616767870365235045092513829045625031530490249758753614202349490939659115209302320937708778067318278844424332068480297455117 : Int) * 310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115) * (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 : Int) = (-11947191618053571384333920245076932048676452906703637029038969798676209007232244321881835385749569322867221848155898899296669153843684786489644237596092511441 : Int) * 310545191483324127413139392195757976461955247104414718113752340166168623699290744769857259740217982158162951231614646672647572369345115 * 382152364826582430179438863391033314050806778920690442323414767105879146813116310962176666305569544564972873038670377982572697913022386195826724074227236864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) = N3.frac (-11947191618053571384333920245076932048676452906703637029038969798676209007232244321881835385749569322867221848155898899296669153843684786489644237596092511441) (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (861792362822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11947191618053571384333920245076932048676452906703637029038969798676209007232244321881835385749569322867221848155898899296669153843684786489644237596092511441 : Int) * 861792362822 + (1 : Int) * 49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880) * (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 : Int) = (-11947191617996663376169613691195026095815862052780000311192396575784705002587672100253684589496469803841198864079934253964247699817717147404412002849965192401 : Int) * 49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 * 861792362822 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) + ((q11EdgeS004G000082P07LogUp - q11EdgeS004G000082P07LogDown) / q11EdgeS004G000082P07LogDown)) = N3.frac (-11947191617996663376169613691195026095815862052780000311192396575784705002587672100253684589496469803841198864079934253964247699817717147404412002849965192401) (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4677094156209126651099013087131113240228036558928992598677148352806201665339462907169278988127526431322560504909772730614041922776337263914530714943488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11947191617996663376169613691195026095815862052780000311192396575784705002587672100253684589496469803841198864079934253964247699817717147404412002849965192401 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880) * (4677094156209126651099013087131113240228036558928992598677148352806201665339462907169278988127526431322560504909772730614041922776337263914530714943488000000000000000000000 : Int) = (2102541647663007779911568717342856715895056489336767870462240755023158321187598794152504170005099560850145184674280060801072076564813375467560418604490695484673101331279359 : Int) * 49042886819411411873027987468515941969853536628155273431504895111921157174349926573479338842548091552504852039962698507763496232171206228464429589525828730880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) + ((q11EdgeS004G000082P07LogUp - q11EdgeS004G000082P07LogDown) / q11EdgeS004G000082P07LogDown)) + ((q11EdgeS004G000082P07LogK : Rat) * L2.hi)) = N3.frac (2102541647663007779911568717342856715895056489336767870462240755023158321187598794152504170005099560850145184674280060801072076564813375467560418604490695484673101331279359) (4677094156209126651099013087131113240228036558928992598677148352806201665339462907169278988127526431322560504909772730614041922776337263914530714943488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14031282468627379953297039261393339720684109676786977796031445058418604996018388721507836964382579293967681514729318191842125768329011791743592144830464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (494274631266 : Int) * 14031282468627379953297039261393339720684109676786977796031445058418604996018388721507836964382579293967681514729318191842125768329011791743592144830464000000000000000000000 ≤ (6307624942903345292170435434800670881875057682583097646812132973512806080075042934876874418986096042558940599766528742277379785481288078338003071040605263649053971126351363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2267802062527391045677979597880343871450128266791598582634692403645774080821275459092543385570152457631645910139273812269502268370770756771197943357549395611491299846258688 rfl
  have hInt115 : (6307624942903345292170435434800670881875057682583097646812132973512806080075042934876874418986096042558940599766528742277379785481288078338003071040605263649053971126351363 : Int) * 1099511627776 < ((494274631266 : Int)+1) * 14031282468627379953297039261393339720684109676786977796031445058418604996018388721507836964382579293967681514729318191842125768329011791743592144830464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11763480406099988907619059663512995849233981409995379213396752654772830915197113262415293578812426836336035604590044379572623499958241034972394201472914604388508700153741311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) + ((q11EdgeS004G000082P07LogK : Rat) * L2.lo))) = N3.frac (494274631266) 1099511627776 := root129_rdn_cert (494274631266 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4677094156209126651099013087131113240228036558928992598677148352806201665339462907169278988127526431322560504909772730614041922776337263914530714943488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((494274631273 : Int)-1) * 4677094156209126651099013087131113240228036558928992598677148352806201665339462907169278988127526431322560504909772730614041922776337263914530714943488000000000000000000000 < (2102541647663007779911568717342856715895056489336767870462240755023158321187598794152504170005099560850145184674280060801072076564813375467560418604490695484673101331279359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4094705597607986534491424047117206020978111957030865044192559695000808471818073206104459815893269547957735958710851903854457177926400491840447418242518903997160638679875583 rfl
  have hInt119 : (2102541647663007779911568717342856715895056489336767870462240755023158321187598794152504170005099560850145184674280060801072076564813375467560418604490695484673101331279359 : Int) * 1099511627776 ≤ (494274631273 : Int) * 4677094156209126651099013087131113240228036558928992598677148352806201665339462907169278988127526431322560504909772730614041922776337263914530714943488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582388558601140116607589040013907219249924601898127554484588657805393193521389701064819172234256883364824546198920826759584744849936772074083296700969096002839361320124416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) + ((q11EdgeS004G000082P07LogUp - q11EdgeS004G000082P07LogDown) / q11EdgeS004G000082P07LogDown)) + ((q11EdgeS004G000082P07LogK : Rat) * L2.hi))) = N3.frac (494274631273) 1099511627776 := root129_rup_cert (494274631273 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082P07LogPositive.lo = N3.frac (247137315633) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G000082P07LogPositive.hi = N3.frac (494274631273) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (494274631266 : Int) * 549755813888 = (247137315633 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) + ((q11EdgeS004G000082P07LogK : Rat) * L2.lo))) = q11EdgeS004G000082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (494274631273 : Int) * 1099511627776 = (494274631273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082P07LogY * q11EdgeS004G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P07LogY) * q11EdgeS004G000082P07LogP6) / ((1 : Rat) - (q11EdgeS004G000082P07LogY ^ 2))))) + ((q11EdgeS004G000082P07LogUp - q11EdgeS004G000082P07LogDown) / q11EdgeS004G000082P07LogDown)) + ((q11EdgeS004G000082P07LogK : Rat) * L2.hi))) = q11EdgeS004G000082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082P07LogValue : QI := ⟨((247137315633 : Rat) / 549755813888), ((494274631273 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P07LogValue_exact : logI q11EdgeS004G000082P07LogArgument = q11EdgeS004G000082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P07LogArgument q11EdgeS004G000082P07LogK q11EdgeS004G000082P07LogPositive q11EdgeS004G000082P07LogValue q11EdgeS004G000082P07LogK_exact q11EdgeS004G000082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P07LogArgument = N3.frac (1109976046968588988866848485896023204249) (708077503841606618796847269151781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (708077503841606618796847269151781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708077503841606618796847269151781640624 rfl
  have hInt7 : (0 : Int) * 708077503841606618796847269151781640625 < (1109976046968588988866848485896023204249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109976046968588988866848485896023204248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P07LogPositive.lo = N3.frac (247137315633) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G000082P07LogPositive.hi = N3.frac (494274631273) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082P07LogValue.lo = N3.frac (247137315633) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G000082P07LogValue.hi = N3.frac (494274631273) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (247137315633 : Int) * 549755813888 = (247137315633 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G000082P07LogPositive.lo = q11EdgeS004G000082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (494274631273 : Int) * 1099511627776 = (494274631273 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082P07LogPositive.hi = q11EdgeS004G000082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P07AtanMagnitude : Rat := ((29982277739141365307 : Rat) / 14527183778750000000)
def q11EdgeS004G000082P07AtanReduced : Rat := ((14527183778750000000 : Rat) / 29982277739141365307)
def q11EdgeS004G000082P07AtanRatio : Rat := ((-927910181641365307 : Rat) / 74491739257032730614)
def q11EdgeS004G000082P07AtanDown : Rat := ((-13696123147 : Rat) / 1099511627776)
def q11EdgeS004G000082P07AtanUp : Rat := ((-6848061573 : Rat) / 549755813888)
def q11EdgeS004G000082P07AtanIndex : Nat := 2
theorem q11EdgeS004G000082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P07AtanArgument = q11EdgeS004G000082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P07AtanArgument = N3.frac (29982277739141365307) (14527183778750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14527183778750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14527183778749999999 rfl
  have hInt5 : (0 : Int) * 14527183778750000000 ≤ (29982277739141365307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29982277739141365307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P07AtanMagnitude = N3.frac (29982277739141365307) (14527183778750000000) := rfl
  have hInt8 : (14527183778750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14527183778750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29982277739141365307 : Int) * 14527183778750000000 = (29982277739141365307 : Int) * 14527183778750000000 := rfl
  have hBridge11 : q11EdgeS004G000082P07AtanArgument = q11EdgeS004G000082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P07AtanMagnitude = q11EdgeS004G000082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P07AtanMagnitude = N3.frac (29982277739141365307) (14527183778750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14527183778750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14527183778749999999 rfl
  have hInt5 : (1 : Int) * 14527183778750000000 < (29982277739141365307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15455093960391365306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14527183778750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14527183778750000000 * (29982277739141365307 : Int) = (14527183778750000000 : Int) * 1 * (29982277739141365307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P07AtanMagnitude) = N3.frac (14527183778750000000) (29982277739141365307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P07AtanReduced = N3.frac (14527183778750000000) (29982277739141365307) := rfl
  have hInt14 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14527183778750000000 : Int) * 29982277739141365307 = (14527183778750000000 : Int) * 29982277739141365307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P07AtanMagnitude) = q11EdgeS004G000082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P07AtanIndex_exact : atIdx q11EdgeS004G000082P07AtanReduced = q11EdgeS004G000082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P07AtanReduced = N3.frac (14527183778750000000) (29982277739141365307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29982277739141365307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29982277739141365306 rfl
  have hInt12 : (1 : Int) * 29982277739141365307 ≤ (14527183778750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86235192490858634693 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (29982277739141365307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29982277739141365306 rfl
  have hInt24 : (3 : Int) * 29982277739141365307 ≤ (14527183778750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26270637012575904079 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (29982277739141365307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29982277739141365306 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (14527183778750000000 : Int) * 8 < (5 : Int) * 29982277739141365307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33693918465706826534 rfl
  have hBridge37 : q11EdgeS004G000082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G000082P07AtanIndex]
theorem q11EdgeS004G000082P07AtanRatio_exact : (q11EdgeS004G000082P07AtanReduced - (q11EdgeS004G000082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P07AtanReduced * ((q11EdgeS004G000082P07AtanIndex : Rat) / 4)) = q11EdgeS004G000082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P07AtanReduced = N3.frac (14527183778750000000) (29982277739141365307) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G000082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G000082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59964555478282730614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14527183778750000000 : Int) * 2 - (1 : Int) * 29982277739141365307) * (59964555478282730614 : Int) = (-927910181641365307 : Int) * 29982277739141365307 * 2 := rfl
  have hBridge16 : (q11EdgeS004G000082P07AtanReduced - ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-927910181641365307) (59964555478282730614) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14527183778750000000 : Int) * (1 : Int) * (29982277739141365307 : Int) = (7263591889375000000 : Int) * 29982277739141365307 * 2 := rfl
  have hBridge22 : (q11EdgeS004G000082P07AtanReduced * ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (7263591889375000000) (29982277739141365307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29982277739141365307 + (7263591889375000000 : Int) * 1) * (29982277739141365307 : Int) = (37245869628516365307 : Int) * 1 * 29982277739141365307 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P07AtanReduced * ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37245869628516365307) (29982277739141365307) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59964555478282730614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29982277739141365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74491739257032730614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37245869628516365307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-927910181641365307 : Int) * 29982277739141365307 * (74491739257032730614 : Int) = (-927910181641365307 : Int) * 59964555478282730614 * (37245869628516365307 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P07AtanReduced - ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P07AtanReduced * ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-927910181641365307) (74491739257032730614) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P07AtanRatio = N3.frac (-927910181641365307) (74491739257032730614) := rfl
  have hInt35 : (74491739257032730614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74491739257032730614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-927910181641365307 : Int) * 74491739257032730614 = (-927910181641365307 : Int) * 74491739257032730614 := rfl
  have hBridge38 : ((q11EdgeS004G000082P07AtanReduced - ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P07AtanReduced * ((q11EdgeS004G000082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P07AtanDown_exact : rdn q11EdgeS004G000082P07AtanRatio = q11EdgeS004G000082P07AtanDown := by
  have hBridge1 : q11EdgeS004G000082P07AtanRatio = N3.frac (-927910181641365307) (74491739257032730614) := rfl
  have hInt2 : 0 < (74491739257032730614 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-13696123147 : Int) * 74491739257032730614 ≤ (-927910181641365307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52113164144396955026 rfl
  have hInt4 : (-927910181641365307 : Int) * 1099511627776 < ((-13696123147 : Int)+1) * 74491739257032730614 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22378575112635775587 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P07AtanRatio) = N3.frac (-13696123147) 1099511627776 := root129_rdn_cert (-13696123147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-13696123147 : Int) * 1099511627776 = (-13696123147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P07AtanRatio) = q11EdgeS004G000082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P07AtanUp_exact : rup q11EdgeS004G000082P07AtanRatio = q11EdgeS004G000082P07AtanUp := by
  have hBridge1 : q11EdgeS004G000082P07AtanRatio = N3.frac (-927910181641365307) (74491739257032730614) := rfl
  have hInt2 : 0 < (74491739257032730614 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-13696123146 : Int)-1) * 74491739257032730614 < (-927910181641365307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52113164144396955025 rfl
  have hInt4 : (-927910181641365307 : Int) * 1099511627776 ≤ (-13696123146 : Int) * 74491739257032730614 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22378575112635775588 rfl
  have hBridge5 : (rup q11EdgeS004G000082P07AtanRatio) = N3.frac (-13696123146) 1099511627776 := root129_rup_cert (-13696123146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P07AtanUp = N3.frac (-6848061573) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-13696123146 : Int) * 549755813888 = (-6848061573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P07AtanRatio) = q11EdgeS004G000082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P07AtanH0 : Rat := ((1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G000082P07AtanH1 : Rat := ((352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G000082P07AtanH2 : Rat := ((174898475147067989066058304074162737196592377322707830772613461381222995659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G000082P07AtanH3 : Rat := ((144671202646347635836877896483252260301155569714959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082P07AtanH4 : Rat := ((13296495761657600819115455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P07AtanP1 : Rat := ((187583789257789183609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082P07AtanP2 : Rat := ((35187677992310664715641092187794714264881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082P07AtanP3 : Rat := ((6600637972980550135202706073234071344123434718538099569535529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082P07AtanP4 : Rat := ((1238172682490544292019006508060158756973594186362366793929686885932299348229944161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082P07AtanP5 : Rat := ((232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082P07AtanP6 : Rat := ((43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082P07AtanH6_exact : hsum (-q11EdgeS004G000082P07AtanDown ^ 2) 6 0 = q11EdgeS004G000082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge8 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (-187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P07AtanH5_exact : hsum (-q11EdgeS004G000082P07AtanDown ^ 2) 5 1 = q11EdgeS004G000082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge8 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (-187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-187583789257789183609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH6)) = q11EdgeS004G000082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P07AtanDown ^ 2) 5 0 q11EdgeS004G000082P07AtanH6 q11EdgeS004G000082P07AtanH5 q11EdgeS004G000082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b413d1c4bddf6b9 : q11EdgeS004G000082P07AtanH4 = N3.frac (13296495761657600819115455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanH4_exact : hsum (-q11EdgeS004G000082P07AtanDown ^ 2) 4 2 = q11EdgeS004G000082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge8 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (-187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P07AtanH4 = N3.frac (13296495761657600819115455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b413d1c4bddf6b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-187583789257789183609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-187583789257789183609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH5) = N3.frac (-187583789257789183609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-187583789257789183609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296495761657600819115455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH5)) = N3.frac (13296495761657600819115455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296495761657600819115455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296495761657600819115455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH5)) = q11EdgeS004G000082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P07AtanDown ^ 2) 4 1 q11EdgeS004G000082P07AtanH5 q11EdgeS004G000082P07AtanH4 q11EdgeS004G000082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa9b7dc78d1b985c : q11EdgeS004G000082P07AtanH3 = N3.frac (144671202646347635836877896483252260301155569714959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanH3_exact : hsum (-q11EdgeS004G000082P07AtanDown ^ 2) 3 3 = q11EdgeS004G000082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge8 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (-187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P07AtanH3 = N3.frac (144671202646347635836877896483252260301155569714959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa9b7dc78d1b985c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P07AtanH4 = N3.frac (13296495761657600819115455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b413d1c4bddf6b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-187583789257789183609 : Int) * (13296495761657600819115455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2494207058821866469557422237108377825964577095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH4) = N3.frac (-2494207058821866469557422237108377825964577095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2494207058821866469557422237108377825964577095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144671202646347635836877896483252260301155569714959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH4)) = N3.frac (144671202646347635836877896483252260301155569714959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144671202646347635836877896483252260301155569714959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144671202646347635836877896483252260301155569714959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH4)) = q11EdgeS004G000082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P07AtanDown ^ 2) 3 2 q11EdgeS004G000082P07AtanH4 q11EdgeS004G000082P07AtanH3 q11EdgeS004G000082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff317596f2773295 : q11EdgeS004G000082P07AtanH2 = N3.frac (174898475147067989066058304074162737196592377322707830772613461381222995659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanH2_exact : hsum (-q11EdgeS004G000082P07AtanDown ^ 2) 2 4 = q11EdgeS004G000082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge8 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (-187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P07AtanH2 = N3.frac (174898475147067989066058304074162737196592377322707830772613461381222995659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff317596f2773295
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P07AtanH3 = N3.frac (144671202646347635836877896483252260301155569714959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa9b7dc78d1b985c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-187583789257789183609 : Int) * (144671202646347635836877896483252260301155569714959 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-3876853198411912537629699877239174065705693595689216285110509349272433 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH3) = N3.frac (-3876853198411912537629699877239174065705693595689216285110509349272433) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-3876853198411912537629699877239174065705693595689216285110509349272433 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174898475147067989066058304074162737196592377322707830772613461381222995659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH3)) = N3.frac (174898475147067989066058304074162737196592377322707830772613461381222995659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174898475147067989066058304074162737196592377322707830772613461381222995659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174898475147067989066058304074162737196592377322707830772613461381222995659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH3)) = q11EdgeS004G000082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P07AtanDown ^ 2) 2 3 q11EdgeS004G000082P07AtanH3 q11EdgeS004G000082P07AtanH2 q11EdgeS004G000082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_82a2da3d6a5a852e : q11EdgeS004G000082P07AtanH1 = N3.frac (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanH1_exact : hsum (-q11EdgeS004G000082P07AtanDown ^ 2) 1 5 = q11EdgeS004G000082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge8 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (-187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P07AtanH1 = N3.frac (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82a2da3d6a5a852e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P07AtanH2 = N3.frac (174898475147067989066058304074162737196592377322707830772613461381222995659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff317596f2773295
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-187583789257789183609 : Int) * (174898475147067989066058304074162737196592377322707830772613461381222995659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-32808118703496280752243421084502091824821526638829576923070967350398334904434897523910960953331 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH2) = N3.frac (-32808118703496280752243421084502091824821526638829576923070967350398334904434897523910960953331) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-32808118703496280752243421084502091824821526638829576923070967350398334904434897523910960953331 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH2)) = N3.frac (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH2)) = q11EdgeS004G000082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P07AtanDown ^ 2) 1 4 q11EdgeS004G000082P07AtanH2 q11EdgeS004G000082P07AtanH1 q11EdgeS004G000082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f65750766a798a17 : q11EdgeS004G000082P07AtanH0 = N3.frac (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanH0_exact : hsum (-q11EdgeS004G000082P07AtanDown ^ 2) 0 6 = q11EdgeS004G000082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge8 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (-187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P07AtanH0 = N3.frac (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f65750766a798a17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P07AtanH1 = N3.frac (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82a2da3d6a5a852e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-187583789257789183609 : Int) * (352405052808246667314426338096891596817621424662208877464338794323315856418901255856264833383581709 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-66105475159362211164586988051290965059474868289902195873095708535023495190432427010449813897517289011365338907455007781 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH1) = N3.frac (-66105475159362211164586988051290965059474868289902195873095708535023495190432427010449813897517289011365338907455007781) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-66105475159362211164586988051290965059474868289902195873095708535023495190432427010449813897517289011365338907455007781 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH1)) = N3.frac (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P07AtanDown ^ 2)) * q11EdgeS004G000082P07AtanH1)) = q11EdgeS004G000082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P07AtanDown ^ 2) 0 5 q11EdgeS004G000082P07AtanH1 q11EdgeS004G000082P07AtanH0 q11EdgeS004G000082P07AtanH1_exact hBridge33
theorem q11EdgeS004G000082P07AtanP0_exact : (q11EdgeS004G000082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1f31a51f40de2dc : q11EdgeS004G000082P07AtanP1 = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanP1_exact : (q11EdgeS004G000082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P07AtanP1 = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1f31a51f40de2dc
  have hBridge2 : q11EdgeS004G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge10 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (187583789257789183609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07AtanP0 * (q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187583789257789183609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (187583789257789183609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P07AtanP0 * (q11EdgeS004G000082P07AtanDown ^ 2)) = q11EdgeS004G000082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07AtanDown ^ 2) 0 q11EdgeS004G000082P07AtanP0 q11EdgeS004G000082P07AtanP1 q11EdgeS004G000082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed048f100add807a : q11EdgeS004G000082P07AtanP2 = N3.frac (35187677992310664715641092187794714264881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanP2_exact : (q11EdgeS004G000082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P07AtanP2 = N3.frac (35187677992310664715641092187794714264881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed048f100add807a
  have hBridge2 : q11EdgeS004G000082P07AtanP1 = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1f31a51f40de2dc
  have hBridge3 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge10 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (187583789257789183609 : Int) * (187583789257789183609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (35187677992310664715641092187794714264881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07AtanP1 * (q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (35187677992310664715641092187794714264881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35187677992310664715641092187794714264881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (35187677992310664715641092187794714264881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P07AtanP1 * (q11EdgeS004G000082P07AtanDown ^ 2)) = q11EdgeS004G000082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07AtanDown ^ 2) 1 q11EdgeS004G000082P07AtanP1 q11EdgeS004G000082P07AtanP2 q11EdgeS004G000082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36c22c51a1944c83 : q11EdgeS004G000082P07AtanP3 = N3.frac (6600637972980550135202706073234071344123434718538099569535529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanP3_exact : (q11EdgeS004G000082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P07AtanP3 = N3.frac (6600637972980550135202706073234071344123434718538099569535529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36c22c51a1944c83
  have hBridge2 : q11EdgeS004G000082P07AtanP2 = N3.frac (35187677992310664715641092187794714264881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed048f100add807a
  have hBridge3 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge10 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35187677992310664715641092187794714264881 : Int) * (187583789257789183609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6600637972980550135202706073234071344123434718538099569535529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07AtanP2 * (q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (6600637972980550135202706073234071344123434718538099569535529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6600637972980550135202706073234071344123434718538099569535529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6600637972980550135202706073234071344123434718538099569535529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P07AtanP2 * (q11EdgeS004G000082P07AtanDown ^ 2)) = q11EdgeS004G000082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07AtanDown ^ 2) 2 q11EdgeS004G000082P07AtanP2 q11EdgeS004G000082P07AtanP3 q11EdgeS004G000082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf1c878719c48be6 : q11EdgeS004G000082P07AtanP4 = N3.frac (1238172682490544292019006508060158756973594186362366793929686885932299348229944161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanP4_exact : (q11EdgeS004G000082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P07AtanP4 = N3.frac (1238172682490544292019006508060158756973594186362366793929686885932299348229944161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf1c878719c48be6
  have hBridge2 : q11EdgeS004G000082P07AtanP3 = N3.frac (6600637972980550135202706073234071344123434718538099569535529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36c22c51a1944c83
  have hBridge3 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge10 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6600637972980550135202706073234071344123434718538099569535529 : Int) * (187583789257789183609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1238172682490544292019006508060158756973594186362366793929686885932299348229944161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07AtanP3 * (q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (1238172682490544292019006508060158756973594186362366793929686885932299348229944161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1238172682490544292019006508060158756973594186362366793929686885932299348229944161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1238172682490544292019006508060158756973594186362366793929686885932299348229944161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P07AtanP3 * (q11EdgeS004G000082P07AtanDown ^ 2)) = q11EdgeS004G000082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07AtanDown ^ 2) 3 q11EdgeS004G000082P07AtanP3 q11EdgeS004G000082P07AtanP4 q11EdgeS004G000082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e83c5edd7c2205f : q11EdgeS004G000082P07AtanP5 = N3.frac (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanP5_exact : (q11EdgeS004G000082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P07AtanP5 = N3.frac (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e83c5edd7c2205f
  have hBridge2 : q11EdgeS004G000082P07AtanP4 = N3.frac (1238172682490544292019006508060158756973594186362366793929686885932299348229944161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf1c878719c48be6
  have hBridge3 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge10 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1238172682490544292019006508060158756973594186362366793929686885932299348229944161 : Int) * (187583789257789183609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07AtanP4 * (q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P07AtanP4 * (q11EdgeS004G000082P07AtanDown ^ 2)) = q11EdgeS004G000082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07AtanDown ^ 2) 4 q11EdgeS004G000082P07AtanP4 q11EdgeS004G000082P07AtanP5 q11EdgeS004G000082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c275347e6bcd4f64 : q11EdgeS004G000082P07AtanP6 = N3.frac (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanP6_exact : (q11EdgeS004G000082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P07AtanP6 = N3.frac (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c275347e6bcd4f64
  have hBridge2 : q11EdgeS004G000082P07AtanP5 = N3.frac (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e83c5edd7c2205f
  have hBridge3 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13696123147 : Int) * (-13696123147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (187583789257789183609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P07AtanDown ^ 2) = (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanDown) := pow_two q11EdgeS004G000082P07AtanDown
  have hBridge10 : (q11EdgeS004G000082P07AtanDown ^ 2) = N3.frac (187583789257789183609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232261123537057779955450682699218201598723174645379971085936002894936228496684324803206133471846457049 : Int) * (187583789257789183609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P07AtanP5 * (q11EdgeS004G000082P07AtanDown ^ 2)) = N3.frac (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P07AtanP5 * (q11EdgeS004G000082P07AtanDown ^ 2)) = q11EdgeS004G000082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P07AtanDown ^ 2) 5 q11EdgeS004G000082P07AtanP5 q11EdgeS004G000082P07AtanP6 q11EdgeS004G000082P07AtanP5_exact hBridge19
def q11EdgeS004G000082P07AtanSeries : QI := ⟨((-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269 : Rat) / (6435 * 2 ^ 520)), ((-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G000082P07AtanShifted : QI := ⟨((950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459 : Rat) / (613689422607421875 * 2 ^ 520)), ((190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G000082P07AtanPositive : QI := ⟨((471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343 : Rat) / (122737884521484375 * 2 ^ 520)), ((2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G000082P07AtanValue : QI := ⟨((615509151857 : Rat) / 549755813888), ((307754575929 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d73222d0a4a2e1d1 : q11EdgeS004G000082P07AtanSeries.lo = N3.frac (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af22e9e77b15dd33 : q11EdgeS004G000082P07AtanSeries.hi = N3.frac (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanSeries_exact : atser q11EdgeS004G000082P07AtanRatio = q11EdgeS004G000082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P07AtanRatio q11EdgeS004G000082P07AtanDown q11EdgeS004G000082P07AtanUp q11EdgeS004G000082P07AtanH0 q11EdgeS004G000082P07AtanP6 q11EdgeS004G000082P07AtanSeries
    q11EdgeS004G000082P07AtanDown_exact q11EdgeS004G000082P07AtanUp_exact q11EdgeS004G000082P07AtanH0_exact q11EdgeS004G000082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P07AtanDown = N3.frac (-13696123147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P07AtanUp = N3.frac (-6848061573) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082P07AtanH0 = N3.frac (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f65750766a798a17
  have hBridge7 : q11EdgeS004G000082P07AtanP6 = N3.frac (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c275347e6bcd4f64
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13696123147 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13696123146 rfl
  have hBridge11 : q11EdgeS004G000082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-13696123147 : Int) * (1278147584177860389668515403153439586828144892582175736655303285779085549403145958914664000059770709271760704787602554213339 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-17505666712940524647873393470255860717823071574364565706426475692664089521673639402510640608946234994769569302286517061397634654057833 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanH0) = N3.frac (-17505666712940524647873393470255860717823071574364565706426475692664089521673639402510640608946234994769569302286517061397634654057833) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G000082P07AtanDown) = N3.frac (13696123147) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13696123147) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13696123147 : Int) * (43568421650352785696698909815933693476347511354777132129631550864390574022684090527769819319094581972925965609460793309841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (596718468243652728896488460219674968638606047282008408386924088375287598920700475346031668664259083241680244901061933439896062989627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G000082P07AtanDown) * q11EdgeS004G000082P07AtanP6) = N3.frac (596718468243652728896488460219674968638606047282008408386924088375287598920700475346031668664259083241680244901061933439896062989627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (596718468243652728896488460219674968638606047282008408386924088375287598920700475346031668664259083241680244901061933439896062989627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (596718468243652728896488460219674968638606047282008408386924088375287598920700475346031668664259083241680244901061933439896062989627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G000082P07AtanDown) * q11EdgeS004G000082P07AtanP6) / (13 : Rat)) = N3.frac (596718468243652728896488460219674968638606047282008408386924088375287598920700475346031668664259083241680244901061933439896062989627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-17505666712940524647873393470255860717823071574364565706426475692664089521673639402510640608946234994769569302286517061397634654057833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (596718468243652728896488460219674968638606047282008408386924088375287598920700475346031668664259083241680244901061933439896062989627 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanH0) - (((-q11EdgeS004G000082P07AtanDown) * q11EdgeS004G000082P07AtanP6) / (13 : Rat))) = N3.frac (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-17505666712940524647873393470255860717823071574364565706426475692664089521673639402510640608946234994769569302286517061397634654057833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (596718468243652728896488460219674968638606047282008408386924088375287598920700475346031668664259083241680244901061933439896062989627 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-275119682224948016854788228283401544690054529075736692632894726692899779112450135734501305492396193588634975802704136811617386870072036891165308279739341730539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanH0) + (((-q11EdgeS004G000082P07AtanDown) * q11EdgeS004G000082P07AtanP6) / (13 : Rat))) = N3.frac (-275119682224948016854788228283401544690054529075736692632894726692899779112450135734501305492396193588634975802704136811617386870072036891165308279739341730539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6848061573 : Int) * 1099511627776 - (-13696123147 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G000082P07AtanUp - q11EdgeS004G000082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-275119682224948016854788228283401544690054529075736692632894726692899779112450135734501305492396193588634975802704136811617386870072036891165308279739341730539 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanH0) + (((-q11EdgeS004G000082P07AtanDown) * q11EdgeS004G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P07AtanUp - q11EdgeS004G000082P07AtanDown)) = N3.frac (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G000082P07AtanSeries.lo = N3.frac (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d73222d0a4a2e1d1
  have hBridge53 : q11EdgeS004G000082P07AtanSeries.hi = N3.frac (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af22e9e77b15dd33
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanH0) - (((-q11EdgeS004G000082P07AtanDown) * q11EdgeS004G000082P07AtanP6) / (13 : Rat))) = q11EdgeS004G000082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G000082P07AtanDown * q11EdgeS004G000082P07AtanH0) + (((-q11EdgeS004G000082P07AtanDown) * q11EdgeS004G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P07AtanUp - q11EdgeS004G000082P07AtanDown)) = q11EdgeS004G000082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e255eabcc132d7a6 : q11EdgeS004G000082P07AtanShifted.lo = N3.frac (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e062594ec81a4ee4 : q11EdgeS004G000082P07AtanShifted.hi = N3.frac (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanShifted_exact : atanS q11EdgeS004G000082P07AtanReduced = q11EdgeS004G000082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P07AtanReduced q11EdgeS004G000082P07AtanRatio q11EdgeS004G000082P07AtanIndex q11EdgeS004G000082P07AtanSeries q11EdgeS004G000082P07AtanShifted
    q11EdgeS004G000082P07AtanIndex_exact q11EdgeS004G000082P07AtanRatio_exact q11EdgeS004G000082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P07AtanSeries.lo = N3.frac (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d73222d0a4a2e1d1
  have hBridge9 : q11EdgeS004G000082P07AtanSeries.hi = N3.frac (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af22e9e77b15dd33
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-275119682224948016854788819034685105906256136599312310111113678912886588300774438789348797027119125082105568374056114428109796133514488942479413776841701461269 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G000082P07AtanSeries.lo) = N3.frac (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-275119682204859564933504818274460966516335503898244463584845637337121104077260868595196113726922023815421404968290650509851135251739829167669088163793364447979 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G000082P07AtanSeries.hi) = N3.frac (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P07AtanShifted.lo = N3.frac (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e255eabcc132d7a6
  have hBridge21 : q11EdgeS004G000082P07AtanShifted.hi = N3.frac (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e062594ec81a4ee4
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G000082P07AtanSeries.lo) = q11EdgeS004G000082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G000082P07AtanSeries.hi) = q11EdgeS004G000082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_75ddb686e1904bc3 : q11EdgeS004G000082P07AtanPositive.lo = N3.frac (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70ea16ddc278a64f : q11EdgeS004G000082P07AtanPositive.hi = N3.frac (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P07AtanPositive_exact : atanP q11EdgeS004G000082P07AtanMagnitude = q11EdgeS004G000082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P07AtanMagnitude q11EdgeS004G000082P07AtanReduced q11EdgeS004G000082P07AtanShifted q11EdgeS004G000082P07AtanPositive
    q11EdgeS004G000082P07AtanReduced_exact q11EdgeS004G000082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P07AtanMagnitude = N3.frac (29982277739141365307) (14527183778750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14527183778750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14527183778749999999 rfl
  have hInt7 : (1 : Int) * 14527183778750000000 < (29982277739141365307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15455093960391365306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P07AtanShifted.lo = N3.frac (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e255eabcc132d7a6
  have hBridge24 : q11EdgeS004G000082P07AtanShifted.hi = N3.frac (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e062594ec81a4ee4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (190080463583564138480170203280328081288538681052681996069780357406930913156263851574437188354645757857911093490619716662748155165594701316592988457866937203483205684794098433 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P07AtanShifted.hi) = N3.frac (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (950402317915904908333375555659482053004518690362238083490416331554653443365944477563073186141516919132848800597325258924388157442307923026260920300519623941347440459337822459 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P07AtanShifted.lo) = N3.frac (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P07AtanPositive.lo = N3.frac (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75ddb686e1904bc3
  have hBridge46 : q11EdgeS004G000082P07AtanPositive.hi = N3.frac (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70ea16ddc278a64f
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P07AtanShifted.hi) = q11EdgeS004G000082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P07AtanShifted.lo) = q11EdgeS004G000082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P07AtanValue_exact : atanI q11EdgeS004G000082P07AtanArgument = q11EdgeS004G000082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P07AtanArgument q11EdgeS004G000082P07AtanMagnitude q11EdgeS004G000082P07AtanPositive q11EdgeS004G000082P07AtanValue
    q11EdgeS004G000082P07AtanMagnitude_exact q11EdgeS004G000082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P07AtanArgument = N3.frac (29982277739141365307) (14527183778750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14527183778750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14527183778749999999 rfl
  have hInt7 : (0 : Int) * 14527183778750000000 ≤ (29982277739141365307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29982277739141365307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P07AtanPositive.lo = N3.frac (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75ddb686e1904bc3
  have hBridge10 : q11EdgeS004G000082P07AtanPositive.hi = N3.frac (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70ea16ddc278a64f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1231018303714 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186749175202156963414465970881903726294339282535138481468116329307290431093982530732461691727820262275588273577303917275681597809161329130788447259935555062011596069475975168 rfl
  have hInt13 : (471673050086735773804771757515826160338016542202515905584156280498001005534727624214380124436779595041708244395033228891829822418969072837895690741522061200616363450410073343 : Int) * 1099511627776 < ((1231018303714 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234536196034076495256231543099808284595942548790603956938383269766681988503299084481015169154523602749730842669913063863204663108294120955174934240817136137988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P07AtanPositive.lo) = N3.frac (1231018303714) 1099511627776 := root129_rdn_cert (1231018303714 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1231018303716 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 933745889907091690419145990218691655076239845636504470654030586003700408157332901191763453850296190225436575570309748725570590118246286419113424880081325000714298463119998975 rfl
  have hInt17 : (2358365250435594653101866382602194991595024863763294225051523903753149711049175391357862688305541885745584810352998065474134708386691372274654632219361754331299489754201853701 : Int) * 1099511627776 ≤ (1231018303716 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1172680966274075602934341579689868399375169310992207721378467409366161689829075174875620850561423134901159005665775156968860714469030964010703482623682130999285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G000082P07AtanPositive.hi) = N3.frac (1231018303716) 1099511627776 := root129_rup_cert (1231018303716 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P07AtanValue.lo = N3.frac (615509151857) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G000082P07AtanValue.hi = N3.frac (307754575929) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1231018303714 : Int) * 549755813888 = (615509151857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P07AtanPositive.lo) = q11EdgeS004G000082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1231018303716 : Int) * 274877906944 = (307754575929 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P07AtanPositive.hi) = q11EdgeS004G000082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P07 : EV := ⟨⟨((-288349241437 : Rat) / 1099511627776), ((-288349241431 : Rat) / 1099511627776)⟩, ⟨((247137315633 : Rat) / 1099511627776), ((494274631273 : Rat) / 2199023255552)⟩, ⟨((615509151857 : Rat) / 549755813888), ((307754575929 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G000082P07AtU_exact : edge q11EdgeS004G000082P07U q11EdgeS004G000082Y = q11EdgeS004G000082P07 := by
  refine q11Edge082_exact q11EdgeS004G000082P07U q11EdgeS004G000082Y q11EdgeS004G000082P07LogArgument q11EdgeS004G000082P07AtanArgument q11EdgeS004G000082P07LogValue q11EdgeS004G000082P07AtanValue q11EdgeS004G000082P07
    q11EdgeS004G000082P07LogArgument_exact q11EdgeS004G000082P07AtanArgument_exact q11EdgeS004G000082P07LogValue_exact q11EdgeS004G000082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P07U = N3.frac (29982277739141365307) (26609725737812605625) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (26609725737812605625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26609725737812605624 rfl
  have hInt18 : (0 : Int) * 26609725737812605625 ≤ (29982277739141365307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29982277739141365307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P07LogValue.lo = N3.frac (247137315633) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G000082P07LogValue.hi = N3.frac (494274631273) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (247137315633 : Int) * (1099511627776 : Int) = (247137315633 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.lo) = N3.frac (247137315633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (494274631273 : Int) * (2199023255552 : Int) = (494274631273 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.hi) = N3.frac (494274631273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P07AtanValue.lo = N3.frac (615509151857) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G000082P07AtanValue.hi = N3.frac (307754575929) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((247137315633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-852374312143 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.lo) - (1 : Rat)) = N3.frac (-852374312143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (29257702860655260604395683840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29982277739141365307 : Int) * (-852374312143 : Int) * (29257702860655260604395683840000 : Int) = (-25556123364381002440992009022901 : Int) * 26609725737812605625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.lo) - (1 : Rat))) = N3.frac (-25556123364381002440992009022901) (29257702860655260604395683840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (615509151857 : Int) * (182860642879095378777473024 : Int) = (111770182081614760495484375 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.lo) = N3.frac (111770182081614760495484375) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (29257702860655260604395683840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (29257702860655260604395683840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25556123364381002440992009022901 : Int) * 182860642879095378777473024 + (111770182081614760495484375 : Int) * 29257702860655260604395683840000) * (29257702860655260604395683840000 : Int) = (-7672894231322640761714509022901 : Int) * 29257702860655260604395683840000 * 182860642879095378777473024 := rfl
  have hBridge57 : ((q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.lo)) = N3.frac (-7672894231322640761714509022901) (29257702860655260604395683840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((494274631273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1704748624279 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1704748624279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26609725737812605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29982277739141365307 : Int) * (-1704748624279 : Int) * (58515405721310521208791367680000 : Int) = (-51112246728552128937810028488653 : Int) * 26609725737812605625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.hi) - (1 : Rat))) = N3.frac (-51112246728552128937810028488653) (58515405721310521208791367680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (307754575929 : Int) * (91430321439547689388736512 : Int) = (55885091040898175146359375 : Int) * 42575561180500169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.hi) = N3.frac (55885091040898175146359375) (91430321439547689388736512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-51112246728552128937810028488653 : Int) * 91430321439547689388736512 + (55885091040898175146359375 : Int) * 58515405721310521208791367680000) * (58515405721310521208791367680000 : Int) = (-15345788462377296844140028488653 : Int) * 58515405721310521208791367680000 * 91430321439547689388736512 := rfl
  have hBridge77 : ((q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.hi)) = N3.frac (-15345788462377296844140028488653) (58515405721310521208791367680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (29257702860655260604395683840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-288349241437 : Int) * 29257702860655260604395683840000 ≤ (-7672894231322640761714509022901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24452278685437226694361506381824 rfl
  have hInt80 : (-7672894231322640761714509022901 : Int) * 1099511627776 < ((-288349241437 : Int)+1) * 29257702860655260604395683840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4805424175218033910034177458175 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.lo))) = N3.frac (-288349241437) 1099511627776 := root129_rdn_cert (-288349241437 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (58515405721310521208791367680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-288349241431 : Int)-1) * 58515405721310521208791367680000 < (-15345788462377296844140028488653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50979799708388069639928542134271 rfl
  have hInt84 : (-15345788462377296844140028488653 : Int) * 1099511627776 ≤ (-288349241431 : Int) * 58515405721310521208791367680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7535606012922451568862825545728 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.hi))) = N3.frac (-288349241431) 1099511627776 := root129_rup_cert (-288349241431 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P07.g.lo = N3.frac (-288349241437) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-288349241437 : Int) * 1099511627776 = (-288349241437 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.lo))) = q11EdgeS004G000082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P07.g.hi = N3.frac (-288349241431) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-288349241431 : Int) * 1099511627776 = (-288349241431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P07AtanValue.hi))) = q11EdgeS004G000082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P07.l.lo = N3.frac (247137315633) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (247137315633 : Int) * 1099511627776 = (247137315633 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.lo) = q11EdgeS004G000082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P07.l.hi = N3.frac (494274631273) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (494274631273 : Int) * 2199023255552 = (494274631273 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P07LogValue.hi) = q11EdgeS004G000082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P07.a.lo = N3.frac (615509151857) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (615509151857 : Int) * 549755813888 = (615509151857 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G000082P07AtanValue.lo = q11EdgeS004G000082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P07.a.hi = N3.frac (307754575929) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (307754575929 : Int) * 274877906944 = (307754575929 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G000082P07AtanValue.hi = q11EdgeS004G000082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P07_exact : edge (q11EdgeS004G000082X - pinnedEdge 7) q11EdgeS004G000082Y = q11EdgeS004G000082P07 := by
  rw [q11EdgeS004G000082P07U_exact]
  exact q11EdgeS004G000082P07AtU_exact

end Li2Lean.P0.Q11Data
end
